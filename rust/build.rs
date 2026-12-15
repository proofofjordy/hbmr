//! Host-only deterministic generator. No table generation runs on the target.
#![forbid(unsafe_code)]
use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf};

const Q: usize = 12289;
const SCALE: u128 = 1 << 96;
const SEEDS: [u128; 2] = [79226720370040487022433944886, 79226765436650140132995742622];
const EXPECTED: [&str; 2] = [
    "cebbfab2d4ee83caa755ef595a4a08fa26fa1fcea293728dfc3f44b08469ab07",
    "44a72ae39bf653f80ebcba56f6e99031986453c35504e8ab20cca0d148cb33ae",
];

// floor(a*b/2^96). Split operands into 48-bit limbs, retaining the carry
// from the low product. The sum of the two cross products fits in u128.
fn scale_mul(a: u128, b: u128) -> u128 {
    assert!(a <= SCALE && b <= SCALE);
    let mask = (1_u128 << 48) - 1;
    let (ah, al) = (a >> 48, a & mask);
    let (bh, bl) = (b >> 48, b & mask);
    ah * bh + ((ah * bl + al * bh + ((al * bl) >> 48)) >> 48)
}

fn weights(mut r: u128) -> [u128; 6145] {
    let z = scale_mul(r, r);
    let mut w = [SCALE; 6145];
    for i in 1..w.len() {
        w[i] = scale_mul(w[i - 1], r);
        r = scale_mul(r, z);
    }
    w
}

fn frequencies<const N: usize>(w: &[u128; N], total: u32) -> [u16; N] {
    let mut f = [0u16; N];
    let mut active: [usize; N] = std::array::from_fn(|i| i);
    let mut count = N;
    let mut remaining = u128::from(total);
    for _ in 0..N {
        let sum: u128 = active[..count].iter().map(|&i| w[i]).sum();
        assert!(sum != 0 && remaining >= count as u128);
        let mut kept = 0;
        for j in 0..count {
            let i = active[j];
            if w[i] * remaining < sum {
                f[i] = 1;
            } else {
                active[kept] = i;
                kept += 1;
            }
        }
        if count == kept {
            let mut units = remaining;
            for &i in &active[..count] {
                let base = w[i] * remaining / sum;
                units -= base;
                f[i] = u16::try_from(base).unwrap();
            }
            active[..count]
                .sort_unstable_by_key(|&i| (std::cmp::Reverse(w[i] * remaining % sum), i));
            for &i in &active[..usize::try_from(units).unwrap()] {
                f[i] += 1;
            }
            assert!(!f.contains(&0));
            assert_eq!(f.iter().copied().map(u32::from).sum::<u32>(), total);
            return f;
        }
        remaining -= (count - kept) as u128;
        count = kept;
    }
    unreachable!("every nonterminal pass removes an index")
}

fn hint_rows<const B: usize>(w: &[u128; 6145], out: &mut Vec<u8>, digest: &mut Sha256) {
    for u in 0..Q {
        let weights: [u128; B] = std::array::from_fn(|i| {
            let distance = (i * Q / B).abs_diff(u);
            w[distance.min(Q - distance)]
        });
        let mut start = 0u16;
        out.extend_from_slice(&start.to_le_bytes());
        for f in frequencies(&weights, 4096) {
            digest.update(f.to_be_bytes());
            start += f;
            out.extend_from_slice(&start.to_le_bytes());
        }
        assert_eq!(start, 4096);
    }
}

fn build_tables(p: usize, dir: &std::path::Path) {
    let w = weights(SEEDS[p]);
    let mut digest = Sha256::new();
    let weights: [u128; 2050] =
        std::array::from_fn(|i| if i == 2049 { 0 } else { w[i.abs_diff(1024)] });
    let mut direct = Vec::with_capacity(65536 * 2);
    let mut coeff = Vec::with_capacity(2050 * 4);
    for (i, f) in frequencies(&weights, 65536).into_iter().enumerate() {
        digest.update(f.to_be_bytes());
        let start = u16::try_from(direct.len() / 2).unwrap();
        coeff.extend_from_slice(&start.to_le_bytes());
        coeff.extend_from_slice(&f.to_le_bytes());
        for _ in 0..f {
            direct.extend_from_slice(&u16::try_from(i).unwrap().to_le_bytes());
        }
    }
    let mut hints = Vec::with_capacity(Q * 64 * 2);
    hint_rows::<4>(&w, &mut hints, &mut digest);
    hint_rows::<8>(&w, &mut hints, &mut digest);
    hint_rows::<16>(&w, &mut hints, &mut digest);
    hint_rows::<32>(&w, &mut hints, &mut digest);
    assert_eq!(format!("{:x}", digest.finalize()), EXPECTED[p]);
    fs::write(dir.join(format!("coeff{p}.bin")), coeff).unwrap();
    fs::write(dir.join(format!("direct{p}.bin")), direct).unwrap();
    fs::write(dir.join(format!("hints{p}.bin")), hints).unwrap();
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let dir = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for p in 0..2 {
        build_tables(p, &dir);
    }
}
