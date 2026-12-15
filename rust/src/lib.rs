//! HBMR v4 reference implementation. The application authenticates registrations
//! and supplies fresh salts and Falcon-MRM preimages. No secret-key operations.
#![no_std]
#![forbid(unsafe_code)]

mod ntt;
mod rans;
mod transcript;
mod wire;

pub const Q: u16 = 12289;
pub const MAX_BODY: usize = 65535;
pub const MAX_STREAM: usize = 8448;
pub const MAX_RECORD: usize = 11 + MAX_BODY - 238 + MAX_STREAM;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Key,
    Salt,
    Length,
    Header,
    State,
    Truncated,
    Escape,
    Terminal,
    Lift,
    Payload,
    Norm,
    Equation,
    Hash,
    Noncanonical,
    Output,
}
pub type Result<T> = core::result::Result<T, Error>;

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Profile {
    Falcon512,
    Falcon1024,
}
#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    M00,
    M01,
    M10,
    M11,
}

impl Mode {
    pub const ALL: [Mode; 4] = [Self::M00, Self::M01, Self::M10, Self::M11];
    const fn bits(self) -> usize {
        self as usize + 2
    }
    fn step(self) -> u16 {
        (Q - 1) >> self.bits()
    }
    fn nearest(self, u: u16) -> u8 {
        // The wrap gap is step+1. All other midpoint ties go to the lower index.
        let step = self.step();
        (((u + step / 2 - 1) / step) & ((1 << self.bits()) - 1)) as u8
    }
}

struct Params {
    n: usize,
    lam: usize,
    t: usize,
    d: usize,
    j: i16,
    limit: u64,
    stream: usize,
    tables: &'static rans::Tables,
}
impl Profile {
    pub const fn degree(self) -> usize {
        self.params().n
    }
    pub const fn salt_len(self) -> usize {
        let p = self.params();
        p.t - p.lam
    }
    pub const fn capacity(self, mode: Mode) -> usize {
        self.params().d * mode.bits() / 8 - 2
    }
    pub const fn max_stream(self) -> usize {
        self.params().stream
    }
    const fn params(self) -> Params {
        match self {
            Self::Falcon512 => Params {
                n: 512,
                lam: 19,
                t: 34,
                d: 478,
                j: 5833,
                limit: 34034726,
                stream: 4236,
                tables: &rans::TABLES[0],
            },
            Self::Falcon1024 => Params {
                n: 1024,
                lam: 38,
                t: 62,
                d: 962,
                j: 8382,
                limit: 70265242,
                stream: 8448,
                tables: &rans::TABLES[1],
            },
        }
    }
}

/// Immutable registration, suitable for sharing across workers. The caller must
/// authenticate the binding. Range checks cannot establish key provenance.
pub struct Context {
    profile: Profile,
    chain: [u8; 32],
    sender: u32,
    key: [u16; 1024],
    packed: [u8; 1792],
}
impl Context {
    pub fn new(profile: Profile, chain: [u8; 32], sender: u32, h: &[u16]) -> Result<Self> {
        let n = profile.degree();
        if h.len() != n || h.iter().any(|&x| x >= Q) {
            return Err(Error::Key);
        }
        let mut c = Self {
            profile,
            chain,
            sender,
            key: [0; 1024],
            packed: [0; 1792],
        };
        c.key[..n].copy_from_slice(h);
        ntt::prepare_key(&mut c.key[..n]);
        transcript::pack(h, &mut c.packed);
        Ok(c)
    }
}

/// Exclusive fixed-size storage. Reuse one per in-flight operation.
pub struct Workspace {
    s1: [i16; 1024],
    s2: [i16; 1024],
    v: [u16; 1024],
    target: [u16; 1024],
    message: [u16; 1024],
    payload: [u8; 603],
    stream: [u8; MAX_STREAM],
}
impl Default for Workspace {
    fn default() -> Self {
        Self::new()
    }
}

/// A single attempt. Discard after a norm failure and prepare with fresh randomness.
#[must_use]
pub struct Prepared<'a> {
    ws: &'a mut Workspace,
    ctx: &'a Context,
    mode: Mode,
    overflow: &'a [u8],
}

/// Available only after the complete verification and re-encoding check.
/// The original body is the concatenation of prefix and overflow.
pub struct Verified<'w, 'r> {
    pub mode: Mode,
    pub prefix: &'w [u8],
    pub overflow: &'r [u8],
    pub salt: &'w [u16],
    pub s1: &'w [i16],
    pub s2: &'w [i16],
}

fn add(x: u16, y: i16) -> u16 {
    let sum = x as i16 + y;
    if sum < 0 {
        (sum + Q as i16) as u16
    } else if sum >= Q as i16 {
        sum as u16 - Q
    } else {
        sum as u16
    }
}
fn norm(v: &[i16]) -> u64 {
    v.iter()
        .map(|&x| {
            let a = x as i32;
            (a * a) as u64
        })
        .sum()
}

impl Workspace {
    pub const fn new() -> Self {
        Self {
            s1: [0; 1024],
            s2: [0; 1024],
            v: [0; 1024],
            target: [0; 1024],
            message: [0; 1024],
            payload: [0; 603],
            stream: [0; MAX_STREAM],
        }
    }

    /// Form c for an external preimage sampler. Supply fresh uniform residues.
    pub fn prepare<'a>(
        &'a mut self,
        c: &'a Context,
        m: Mode,
        body: &'a [u8],
        rho: &[u16],
    ) -> Result<Prepared<'a>> {
        let p = c.profile.params();
        if body.len() > MAX_BODY {
            return Err(Error::Length);
        }
        if rho.len() != p.t - p.lam || rho.iter().any(|&x| x >= Q) {
            return Err(Error::Salt);
        }
        let len = body.len().min(c.profile.capacity(m));
        let overflow = &body[len..];
        self.payload.fill(0);
        self.payload[..2].copy_from_slice(&(len as u16).to_be_bytes());
        self.payload[2..2 + len].copy_from_slice(&body[..len]);
        for j in 0..p.d {
            self.message[p.t + j] = self.symbol(m, j) as u16 * m.step();
        }
        let (first, rest) = self.target[..p.n].split_at_mut(p.lam);
        transcript::h1(
            c,
            m,
            overflow,
            rho,
            &self.message[p.t..p.n],
            &mut self.stream,
            first,
        );
        transcript::h2(c, first, rest);
        for (x, &a) in rest
            .iter_mut()
            .zip(rho.iter().chain(&self.message[p.t..p.n]))
        {
            *x = add(*x, a as i16);
        }
        Ok(Prepared {
            ws: self,
            ctx: c,
            mode: m,
            overflow,
        })
    }
}

impl Prepared<'_> {
    pub fn target(&self) -> &[u16] {
        &self.ws.target[..self.ctx.profile.degree()]
    }

    /// Accept only the exact preimage of this target. Output is unchanged on error.
    /// Only Norm permits a new attempt. Do not retry for size or hint selection.
    pub fn finish(self, s1: &[i16], s2: &[i16], out: &mut [u8]) -> Result<usize> {
        let p = self.ctx.profile.params();
        if s1.len() != p.n || s2.len() != p.n {
            return Err(Error::Length);
        }
        if norm(s1) + norm(s2) > p.limit {
            return Err(Error::Norm);
        }
        let ws = self.ws;
        ntt::multiply(&self.ctx.key[..p.n], s2, &mut ws.v[..p.n]);
        let mut diff = 0;
        for (i, &x) in s1.iter().enumerate() {
            diff |= add(ws.v[i], x) ^ ws.target[i];
        }
        if diff != 0 {
            return Err(Error::Equation);
        }
        ws.s1[..p.n].copy_from_slice(s1);
        ws.s2[..p.n].copy_from_slice(s2);
        let (header, stream) = ws.encode(self.ctx, self.mode, self.overflow);
        let used = 11 + self.overflow.len() + stream.len();
        let dst = out.get_mut(..used).ok_or(Error::Output)?;
        dst[..11].copy_from_slice(&header);
        dst[11..11 + self.overflow.len()].copy_from_slice(self.overflow);
        dst[11 + self.overflow.len()..].copy_from_slice(stream);
        Ok(used)
    }
}

#[cfg(test)]
mod tests;
