//! Experimental v5 grid salt. The buffer begins with 4 or 1 alignment bits
//! skipped by the symbol reader, so the body length remains byte-aligned.
use crate::{Error, Q, Result};

const LIMBS: usize = 11; // ceil(327/32)

// The caller has already checked the salt length and digits.
pub(crate) fn pack(rho: &[u16], dst: &mut [u8]) {
    let mut limbs = [0u32; LIMBS];
    let words = &mut limbs[..dst.len().div_ceil(4)];
    for &digit in rho {
        let mut carry = digit as u64;
        for word in &mut *words {
            let x = *word as u64 * Q as u64 + carry;
            *word = x as u32;
            carry = x >> 32;
        }
        debug_assert_eq!(carry, 0);
    }
    for (chunk, word) in dst.rchunks_mut(4).zip(words) {
        chunk.copy_from_slice(&word.to_be_bytes()[4 - chunk.len()..]);
    }
}

pub(crate) fn unpack(src: &[u8], rho: &mut [u16]) -> Result<()> {
    let mut limbs = [0u32; LIMBS];
    let words = &mut limbs[..src.len().div_ceil(4)];
    for (chunk, word) in src.rchunks(4).zip(&mut *words) {
        let mut bytes = [0; 4];
        bytes[4 - chunk.len()..].copy_from_slice(chunk);
        *word = u32::from_be_bytes(bytes);
    }
    for digit in rho.iter_mut().rev() {
        let mut rem = 0u64;
        for word in words.iter_mut().rev() {
            let x = (rem << 32) | *word as u64;
            *word = (x / Q as u64) as u32;
            rem = x % Q as u64;
        }
        *digit = rem as u16;
    }
    // A nonzero quotient is an unused rank, never reduce it modulo q^gamma.
    if words.iter().any(|&x| x != 0) {
        return Err(Error::Salt);
    }
    Ok(())
}

#[cfg(all(test, feature = "grid-salt"))]
mod tests {
    use super::*;
    use crate::{MAX_BODY, MAX_RECORD, MAX_STREAM, Mode, PAYLOAD, Profile};

    #[test]
    fn grid_bounds() {
        for (profile, caps) in [
            (Profile::Falcon512, [95, 157, 219, 280]),
            (Profile::Falcon1024, [203, 326, 450, 573]),
        ] {
            let p = profile.layout::<true>();
            assert!(p.stream <= MAX_STREAM);
            assert!(profile.salt_len() <= p.lam);
            for (m, cap) in Mode::ALL.into_iter().zip(caps) {
                assert_eq!(profile.grid_capacity(m), cap);
                assert!((p.skip() + m.bits() * p.d).div_ceil(8) < PAYLOAD);
                assert!(11 + MAX_BODY - cap + p.stream <= MAX_RECORD);
            }
        }
    }

    #[test]
    fn rank_boundaries() {
        for (size, gamma) in [(26, 15), (41, 24)] {
            let mut buf = [0; 41];
            let rank = &mut buf[..size];
            let mut recovered = [0; 24];
            let rho = &mut recovered[..gamma];
            pack(&[0; 24][..gamma], rank);
            assert!(rank.iter().all(|&b| b == 0));
            unpack(rank, rho).unwrap();
            assert_eq!(rho, &[0; 24][..gamma]);
            pack(&[Q - 1; 24][..gamma], rank);
            unpack(rank, rho).unwrap();
            assert_eq!(rho, &[Q - 1; 24][..gamma]);
            // q^gamma - 1 is even. Incrementing the low byte cannot carry.
            rank[size - 1] += 1;
            assert_eq!(unpack(rank, rho), Err(Error::Salt));
            rank.fill(255);
            rank[0] >>= if gamma == 15 { 4 } else { 1 };
            assert_eq!(unpack(rank, rho), Err(Error::Salt));
        }
    }
}
