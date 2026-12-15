use crate::{
    Context, Error, MAX_BODY, Mode, Profile, Q, Result, Verified, Workspace, add, norm, ntt,
    rans::{Reader, Writer},
    transcript,
};

fn symbol(payload: &[u8], m: Mode, j: usize, skip: usize) -> u8 {
    let k = m.bits();
    let bit = j * k + skip;
    let i = bit / 8;
    let pair = u16::from_be_bytes([payload[i], payload[i + 1]]);
    ((pair >> (16 - k - bit % 8)) & ((1 << k) - 1)) as u8
}

fn unlift(tail: &mut [i16], j: usize) -> Result<()> {
    let x = tail.get_mut(j).ok_or(Error::Lift)?;
    *x = if *x > 0 { *x - Q as i16 } else { *x + Q as i16 };
    if !(6145..=8382).contains(&x.abs()) {
        return Err(Error::Lift);
    }
    Ok(())
}

impl Workspace {
    pub(super) fn symbol(&self, m: Mode, j: usize, skip: usize) -> u8 {
        symbol(&self.payload, m, j, skip)
    }

    pub(super) fn encode<const GRID: bool>(
        &mut self,
        c: &Context,
        m: Mode,
        ov: &[u8],
    ) -> ([u8; 11], &[u8]) {
        let p = c.profile.layout::<GRID>();
        let mut lift = None;
        let mut hint = false;
        // Recompute the observations from the integer witness and canonical
        // payload. Never copy the input control bits or trust decoded guesses.
        for (j, &x) in self.s1[p.t..p.n].iter().enumerate() {
            let b = symbol(&self.payload, m, j, p.skip());
            let u = add(b as u16 * m.step(), -x);
            self.v[j] = u;
            hint |= m.nearest(u) != b;
            if x.abs() > 6144 {
                debug_assert!(lift.is_none());
                lift = Some(j);
            }
        }
        let mut w = Writer::new(&mut self.stream, &p);
        if let Some(j) = lift {
            w.word(j as u16);
        }
        if hint {
            for j in (0..p.d).rev() {
                w.hint(m, self.v[j], symbol(&self.payload, m, j, p.skip()));
            }
        }
        for &x in self.s1[..p.t].iter().rev() {
            w.coeff(x);
        }
        for &x in self.s2[..p.n].iter().rev() {
            w.coeff(x);
        }
        let mut head = [0u8; 11];
        head[..4].copy_from_slice(if GRID { b"HBM5" } else { b"HBM4" });
        head[4..8].copy_from_slice(&c.sender.to_be_bytes());
        head[8] = 16 * lift.is_some() as u8 + 8 * c.profile as u8 + 2 * m as u8 + hint as u8;
        head[9..].copy_from_slice(&(ov.len() as u16).to_be_bytes());
        let data = w.finish();
        assert!(data.len() <= p.stream);
        (head, data)
    }

    fn front<const GRID: bool>(&mut self, c: &Context, r: &mut Reader<'_>) -> Result<()> {
        let p = c.profile.layout::<GRID>();
        for x in &mut self.s2[..p.n] {
            *x = r.coeff()?;
        }
        for x in &mut self.s1[..p.t] {
            *x = r.coeff()?;
        }
        if norm(&self.s2[..p.n]) + norm(&self.s1[..p.t]) > p.limit {
            return Err(Error::Norm);
        }
        ntt::multiply(&c.key[..p.n], &self.s2[..p.n], &mut self.v[..p.n]);
        for i in 0..p.lam {
            self.target[i] = add(self.v[i], self.s1[i]);
        }
        let (first, mask) = self.target[..p.n].split_at_mut(p.lam);
        transcript::h2::<GRID>(c, first, mask);
        for i in p.lam..p.t {
            self.message[i] = add(add(self.v[i], self.s1[i]), -(self.target[i] as i16));
        }
        Ok(())
    }

    fn tail<const GRID: bool>(
        &mut self,
        c: &Context,
        m: Mode,
        ctrl: u8,
        mut r: Reader<'_>,
    ) -> Result<()> {
        let p = c.profile.layout::<GRID>();
        let k = m.bits();
        self.payload.fill(0);
        for j in 0..p.d {
            let i = p.t + j;
            let u = add(self.v[i], -(self.target[i] as i16));
            let b = if ctrl & 1 != 0 {
                r.hint(m, u)?
            } else {
                m.nearest(u)
            };
            self.message[i] = b as u16 * m.step();
            let x = add(self.message[i], -(u as i16)) as i16;
            self.s1[i] = if x > 6144 { x - Q as i16 } else { x };
            let bit = j * k + p.skip();
            let [a, b] = ((b as u16) << (16 - k - bit % 8)).to_be_bytes();
            self.payload[bit / 8] |= a;
            self.payload[bit / 8 + 1] |= b;
        }
        if ctrl & 16 != 0 {
            unlift(&mut self.s1[p.t..p.n], r.word()? as usize)?;
        }
        r.finish()?;
        if norm(&self.s1[..p.n]) + norm(&self.s2[..p.n]) > p.limit {
            return Err(Error::Norm);
        }
        Ok(())
    }

    /// Verify a single externally delimited record. No partial output is exposed.
    pub fn verify<'w, 'r>(&'w mut self, c: &Context, record: &'r [u8]) -> Result<Verified<'w, 'r>> {
        self.verify_inner::<false>(c, record)
    }

    /// Experimental HBM5 only. Never falls back to v4.
    #[cfg(feature = "grid-salt")]
    pub fn verify_grid<'w, 'r>(
        &'w mut self,
        c: &Context,
        record: &'r [u8],
    ) -> Result<Verified<'w, 'r>> {
        self.verify_inner::<true>(c, record)
    }

    fn verify_inner<'w, 'r, const GRID: bool>(
        &'w mut self,
        c: &Context,
        record: &'r [u8],
    ) -> Result<Verified<'w, 'r>> {
        let (head, data) = record.split_first_chunk::<11>().ok_or(Error::Length)?;
        let ctrl = head[8];
        if &head[..4] != if GRID { b"HBM5" } else { b"HBM4" }
            || head[4..8] != c.sender.to_be_bytes()
            || ctrl >= 32
            || ((ctrl >> 3) & 1) != c.profile as u8
            || (ctrl & 16 != 0 && c.profile == Profile::Falcon512)
        {
            return Err(Error::Header);
        }
        let m = Mode::ALL[(ctrl >> 1 & 3) as usize];
        let p = c.profile.layout::<GRID>();
        let cap = p.capacity(m);
        let ov_len = u16::from_be_bytes([head[9], head[10]]) as usize;
        if ov_len > MAX_BODY - cap {
            return Err(Error::Length);
        }
        let (ov, stream) = data.split_at_checked(ov_len).ok_or(Error::Length)?;
        let mut r = Reader::new(stream, &p)?;
        self.front::<GRID>(c, &mut r)?;
        self.tail::<GRID>(c, m, ctrl, r)?;
        // The first lambda message slots are unused in both layouts.
        // In grid mode recover the salt there without overwriting grid points.
        let salt = if GRID {
            0..c.profile.salt_len()
        } else {
            p.lam..p.t
        };
        if GRID {
            crate::grid::unpack(
                &self.payload[..p.rank_bytes()],
                &mut self.message[salt.clone()],
            )?;
        }
        let payload = &self.payload[p.rank_bytes()..];
        let len = u16::from_be_bytes([payload[0], payload[1]]) as usize;
        // Includes all unused bits. With overflow the entire prefix must be full.
        if len > cap || (ov_len > 0 && len != cap) || payload[2 + len..].iter().any(|&x| x != 0) {
            return Err(Error::Payload);
        }
        transcript::h1::<GRID>(
            c,
            m,
            ov,
            &self.message[salt.clone()],
            &self.message[p.t..p.n],
            &mut self.stream,
            &mut self.v[..p.lam],
        );
        if self.v[..p.lam] != self.target[..p.lam] {
            return Err(Error::Hash);
        }
        // The canonical split above establishes that the overflow is exactly
        // this same slice. Compare every remaining byte, including flags.
        let (expected, encoded) = self.encode::<GRID>(c, m, ov);
        if head != &expected || stream != encoded {
            return Err(Error::Noncanonical);
        }
        Ok(Verified {
            mode: m,
            prefix: &self.payload[p.rank_bytes() + 2..p.rank_bytes() + 2 + len],
            overflow: ov,
            salt: &self.message[salt.clone()],
            s1: &self.s1[..p.n],
            s2: &self.s2[..p.n],
        })
    }
}
#[test]
fn lift_boundaries() {
    for x in [6145, 8382, -6145, -8382] {
        let mut tail = [if x > 0 { x - Q as i16 } else { x + Q as i16 }];
        unlift(&mut tail, 0).unwrap();
        assert_eq!(tail, [x]);
    }
    assert_eq!(unlift(&mut [0], 0), Err(Error::Lift));
    assert_eq!(unlift(&mut [6144], 1), Err(Error::Lift));
}
