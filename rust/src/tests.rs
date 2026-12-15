use super::*;
const PROFILES: [Profile; 2] = [Profile::Falcon512, Profile::Falcon1024];

#[test]
fn all_nearest() {
    for m in Mode::ALL {
        for u in 0..Q {
            let b = (0..1u16 << m.bits())
                .min_by_key(|&b| {
                    let diff = u.abs_diff(b * m.step());
                    diff.min(Q - diff)
                })
                .unwrap();
            assert_eq!(m.nearest(u), b as u8);
        }
    }
}
#[test]
fn all_coefficients() {
    let mut out = [0; MAX_STREAM];
    for profile in PROFILES {
        let p = profile.params();
        for x in -p.j..=p.j {
            let mut w = rans::Writer::new(&mut out, &p);
            w.coeff(x);
            let mut r = rans::Reader::new(w.finish(), &p).unwrap();
            assert_eq!(r.coeff(), Ok(x));
            r.finish().unwrap();
        }
    }
}
#[test]
fn convolution() {
    for profile in PROFILES {
        let p = profile.params();
        let mut h: [u16; 1024] = core::array::from_fn(|i| ((i * 137 + 1) % Q as usize) as u16);
        let s: [i16; 1024] = core::array::from_fn(|i| ((i * 317) % 11001) as i16 - 5500);
        let mut expected = [0i64; 1024];
        for (i, &a) in h[..p.n].iter().enumerate() {
            for (j, &b) in s[..p.n].iter().enumerate() {
                let v = a as i64 * b as i64;
                if i + j >= p.n {
                    expected[i + j - p.n] -= v;
                } else {
                    expected[i + j] += v;
                }
            }
        }
        let mut v = [0; 1024];
        ntt::prepare_key(&mut h[..p.n]);
        ntt::multiply(&h[..p.n], &s[..p.n], &mut v[..p.n]);
        for i in 0..p.n {
            assert_eq!(v[i] as i64, expected[i].rem_euclid(Q as i64));
        }
    }
}
