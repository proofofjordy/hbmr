//! Section 2. Each vector is padded separately, including the short salt.
use crate::{Context, Mode, Q};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};

pub(crate) fn pack(xs: &[u16], out: &mut [u8]) -> usize {
    let mut bits = 0;
    let mut v = 0u32;
    let mut n = 0;
    for &x in xs {
        debug_assert!(x < Q);
        v = (v << 14) | x as u32;
        bits += 14;
        for _ in 0..2 {
            if bits < 8 {
                break;
            }
            bits -= 8;
            out[n] = (v >> bits) as u8;
            n += 1;
        }
    }
    if bits != 0 {
        out[n] = (v << (8 - bits)) as u8;
        n += 1;
    }
    n
}

fn point(hash: Shake256, out: &mut [u16]) {
    let mut reader = hash.finalize_xof();
    let mut block = [0u8; 136];
    let mut slots = out.iter_mut();
    // SHAKE rejection sampling is the sole data-dependent unbounded loop.
    // Never replace discarded words by biased samples or truncate the XOF.
    while slots.len() != 0 {
        reader.read(&mut block);
        for &pair in block.as_chunks::<2>().0 {
            let x = u16::from_be_bytes(pair);
            if x < 5 * Q {
                let Some(dst) = slots.next() else {
                    return;
                };
                *dst = x % Q;
            }
        }
    }
}

pub(crate) fn h1<const GRID: bool>(
    c: &Context,
    m: Mode,
    ov: &[u8],
    rho: &[u16],
    m1: &[u16],
    buf: &mut [u8],
    out: &mut [u16],
) {
    let mut h = Shake256::default();
    h.update(if GRID { b"HBMR5/H1" } else { b"HBMR4/H1" });
    h.update(&[c.profile as u8]);
    for v in [rho, m1] {
        let n = pack(v, buf);
        h.update(&buf[..n]);
    }
    h.update(if GRID { b"HBMR5/M2" } else { b"HBMR4/M2" });
    h.update(&[c.profile as u8]);
    h.update(&c.chain);
    h.update(&c.packed[..c.profile.degree() * 7 / 4]);
    h.update(&c.sender.to_be_bytes());
    h.update(&[m as u8]);
    h.update(&(ov.len() as u16).to_be_bytes());
    h.update(ov);
    point(h, out);
}

pub(crate) fn h2<const GRID: bool>(c: &Context, first: &[u16], out: &mut [u16]) {
    let mut buf = [0; 67];
    let n = pack(first, &mut buf);
    let mut h = Shake256::default();
    h.update(if GRID { b"HBMR5/H2" } else { b"HBMR4/H2" });
    h.update(&[c.profile as u8]);
    h.update(&buf[..n]);
    point(h, out);
}
