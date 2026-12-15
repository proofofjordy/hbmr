//! Negacyclic NTT in bit-reversed order, with an immutable transformed key.
use crate::Q;

const R: u32 = 65536;
const MOD: u32 = Q as u32;

// 7 has order 2048. Smaller transforms reuse the same twiddle prefix.
const fn roots(inverse: bool) -> [u16; 1024] {
    let mut table = [0u16; 1024];
    let mut i = 0usize;
    while i < 1024 {
        let e = (i as u16).reverse_bits() >> 6;
        let mut k = if inverse { 2048 - e } else { e };
        let mut power = 7;
        let mut v = R % MOD;
        while k > 0 {
            if k & 1 != 0 {
                v = v * power % MOD;
            }
            power = power * power % MOD;
            k >>= 1;
        }
        table[i] = v as u16;
        i += 1;
    }
    table
}
static ROOTS: [u16; 1024] = roots(false);
static INVERSE: [u16; 1024] = roots(true);

#[inline(always)]
fn reduce(x: u16) -> u16 {
    if x >= Q { x - Q } else { x }
}

#[inline(always)]
fn product(x: u16, y: u16) -> u16 {
    // 12287 = -1/q mod 2^16. Only the low limb wraps.
    let a = u32::from(x) * u32::from(y);
    let b = (a as u16).wrapping_mul(12287);
    reduce(((a + u32::from(b) * MOD) >> 16) as u16)
}

fn transform<const INVERSE_PASS: bool>(a: &mut [u16]) {
    let n = a.len();
    debug_assert!(n == 512 || n == 1024);
    let twiddles = if INVERSE_PASS { &INVERSE } else { &ROOTS };
    for level in 0..n.ilog2() {
        let m = if INVERSE_PASS {
            n >> (level + 1)
        } else {
            1 << level
        };
        let width = n / m;
        let groups = a.chunks_exact_mut(width);
        for (chunk, &w) in groups.zip(&twiddles[m..m * 2]) {
            let (left, right) = chunk.split_at_mut(width / 2);
            for (x, y) in left.iter_mut().zip(right) {
                let a = *x;
                let b = if INVERSE_PASS { *y } else { product(*y, w) };
                *x = reduce(a.wrapping_add(b));
                let diff = reduce(a.wrapping_add(Q).wrapping_sub(b));
                *y = if INVERSE_PASS { product(diff, w) } else { diff };
            }
        }
    }
}

pub(crate) fn prepare_key(h: &mut [u16]) {
    transform::<false>(h);
    // Fold 1/n and the Montgomery scale for pointwise multiplication into h.
    let factor = R / h.len() as u32;
    for x in h {
        *x = (u32::from(*x) * factor % MOD) as u16;
    }
}

pub(crate) fn multiply(key: &[u16], s2: &[i16], v: &mut [u16]) {
    assert_eq!(key.len(), v.len());
    assert_eq!(key.len(), s2.len());
    for (dst, &x) in v.iter_mut().zip(s2) {
        // The caller has already checked the norm, hence |x| < q.
        *dst = if x < 0 {
            (x + Q as i16) as u16
        } else {
            x as u16
        };
    }
    transform::<false>(v);
    for (x, &y) in v.iter_mut().zip(key) {
        *x = product(*x, y);
    }
    transform::<true>(v);
}
