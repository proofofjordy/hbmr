//! Byte-normalized rANS. Each interval requires at most two byte transfers.
use crate::{Error, MAX_STREAM, Mode, Params, Q, Result};

const L: u32 = 1 << 23;
const ESC: usize = 2049;
pub(crate) struct Tables {
    coeff: &'static [u8; 8200],
    direct: &'static [u8; 131072],
    hints: &'static [u8; Q as usize * 128],
}
macro_rules! tables {
    ($p:literal) => {
        Tables {
            coeff: include_bytes!(concat!(env!("OUT_DIR"), "/coeff", $p, ".bin")),
            direct: include_bytes!(concat!(env!("OUT_DIR"), "/direct", $p, ".bin")),
            hints: include_bytes!(concat!(env!("OUT_DIR"), "/hints", $p, ".bin")),
        }
    };
}
pub(crate) static TABLES: [Tables; 2] = [tables!("0"), tables!("1")];

impl Tables {
    #[inline]
    fn interval(&self, i: usize) -> (u32, u32) {
        let [a, b, c, d] = self.coeff.as_chunks::<4>().0[i];
        (
            u16::from_le_bytes([a, b]) as u32,
            u16::from_le_bytes([c, d]) as u32,
        )
    }
    #[inline]
    fn row(&self, m: Mode, u: u16) -> &[[u8; 2]] {
        let b = 1usize << m.bits();
        let start = (b - 4 + m as usize) * Q as usize + (b + 1) * u as usize;
        &self.hints.as_chunks::<2>().0[start..start + b + 1]
    }
}

pub(crate) struct Reader<'a> {
    data: &'a [u8],
    x: u32,
    tables: &'static Tables,
    j: i16,
}

impl<'a> Reader<'a> {
    pub fn new(stream: &'a [u8], p: &Params) -> Result<Self> {
        if !(4..=p.stream).contains(&stream.len()) {
            return Err(Error::Length);
        }
        let (head, data) = stream.split_first_chunk::<4>().ok_or(Error::Length)?;
        let x = u32::from_be_bytes(*head);
        if !(L..256 * L).contains(&x) {
            return Err(Error::State);
        }
        Ok(Self {
            data,
            x,
            tables: p.tables,
            j: p.j,
        })
    }
    #[inline]
    fn refill(&mut self) -> Result<()> {
        let (&byte, rest) = self.data.split_first().ok_or(Error::Truncated)?;
        self.data = rest;
        self.x = (self.x << 8) | byte as u32;
        Ok(())
    }
    #[inline]
    fn advance<const K: u32>(&mut self, slot: u32, c: u32, f: u32) -> Result<()> {
        debug_assert!(c <= slot && slot < c + f);
        self.x = f * (self.x >> K) + (slot - c);
        if self.x < L {
            self.refill()?;
        }
        if self.x < L {
            self.refill()?;
        }
        debug_assert!((L..256 * L).contains(&self.x));
        Ok(())
    }
    pub fn word(&mut self) -> Result<u16> {
        let hi = self.x as u8;
        self.x >>= 8;
        self.refill()?;
        let lo = self.x as u8;
        self.x >>= 8;
        self.refill()?;
        Ok(u16::from_be_bytes([hi, lo]))
    }
    pub fn coeff(&mut self) -> Result<i16> {
        let slot = self.x & 65535;
        let i = u16::from_le_bytes(self.tables.direct.as_chunks::<2>().0[slot as usize]) as usize;
        let (c, f) = self.tables.interval(i);
        self.advance::<16>(slot, c, f)?;
        if i != ESC {
            return Ok(i as i16 - 1024);
        }
        let x = self.word()? as i32 - self.j as i32;
        if !(1025..=self.j as i32).contains(&x.abs()) {
            return Err(Error::Escape);
        }
        Ok(x as i16)
    }
    pub fn hint(&mut self, m: Mode, u: u16) -> Result<u8> {
        let row = self.tables.row(m, u);
        let slot = (self.x & 4095) as u16;
        let i = row[1..row.len() - 1].partition_point(|&a| u16::from_le_bytes(a) <= slot);
        let c = u16::from_le_bytes(row[i]);
        let f = u16::from_le_bytes(row[i + 1]) - c;
        self.advance::<12>(slot as u32, c as u32, f as u32)?;
        Ok(i as u8)
    }
    pub fn finish(self) -> Result<()> {
        if self.x != L || !self.data.is_empty() {
            return Err(Error::Terminal);
        }
        Ok(())
    }
}

pub(crate) struct Writer<'a> {
    out: &'a mut [u8; MAX_STREAM],
    pos: usize,
    x: u32,
    tables: &'static Tables,
    j: i16,
}

impl<'a> Writer<'a> {
    pub fn new(out: &'a mut [u8; MAX_STREAM], p: &Params) -> Self {
        Self {
            out,
            pos: MAX_STREAM,
            x: L,
            tables: p.tables,
            j: p.j,
        }
    }
    #[inline]
    fn emit(&mut self) {
        // Fixed call counts bound the writer even if every coefficient escapes.
        self.pos -= 1;
        self.out[self.pos] = self.x as u8;
        self.x >>= 8;
    }
    #[inline]
    fn push<const K: u32>(&mut self, c: u32, f: u32) {
        let threshold = ((L >> K) * 256) * f;
        if self.x >= threshold {
            self.emit();
        }
        if self.x >= threshold {
            self.emit();
        }
        let q = self.x / f;
        self.x = (q << K) + (self.x - q * f) + c;
        debug_assert!((L..256 * L).contains(&self.x));
    }
    pub fn word(&mut self, x: u16) {
        for byte in x.to_le_bytes() {
            self.emit();
            self.x = (self.x << 8) | byte as u32;
        }
    }
    pub fn coeff(&mut self, x: i16) {
        debug_assert!(x.unsigned_abs() <= self.j as u16);
        let i = if x.abs() > 1024 {
            self.word((x + self.j) as u16);
            ESC
        } else {
            (x + 1024) as usize
        };
        let (c, f) = self.tables.interval(i);
        self.push::<16>(c, f);
    }
    pub fn hint(&mut self, m: Mode, u: u16, b: u8) {
        let row = self.tables.row(m, u);
        let i = b as usize;
        let c = u16::from_le_bytes(row[i]);
        let f = u16::from_le_bytes(row[i + 1]) - c;
        self.push::<12>(c as u32, f as u32);
    }
    pub fn finish(self) -> &'a [u8] {
        let stream = &mut self.out[self.pos - 4..];
        stream[..4].copy_from_slice(&self.x.to_be_bytes());
        stream
    }
}
