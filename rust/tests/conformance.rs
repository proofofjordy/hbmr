mod common;
use common::{PROFILES, case};
use hbmr::{Context, Error, MAX_BODY, MAX_RECORD, Q, Workspace};

#[test]
fn known_answers() {
    let mut ws = Workspace::new();
    let mut buf = [0; MAX_RECORD];
    for p in PROFILES {
        for i in 0..20 {
            let a = case(p, i);
            let ready = ws.prepare(&a.c, a.m, &a.body, &a.salt).unwrap();
            assert_eq!(&ready.target()[..a.first.len()], a.first);
            for (j, &x) in a.salt.iter().enumerate() {
                assert_eq!(ready.target()[a.first.len() + j], (x + a.mask[j]) % Q);
            }
            let n = ready.finish(&a.s1, &a.s2, &mut buf).unwrap();
            assert_eq!(&buf[..n], a.record, "{p:?} {i}");
            let v = ws.verify(&a.c, &a.record).unwrap();
            assert_eq!(v.mode, a.m);
            assert_eq!(v.salt, a.salt);
            assert_eq!(v.s1, a.s1);
            assert_eq!(v.s2, a.s2);
            assert_eq!(
                a.body.split_at(p.capacity(a.m).min(a.body.len())),
                (v.prefix, v.overflow)
            );
        }
    }
}

fn hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}
#[test]
fn rejection_corpus() {
    let mut ws = Workspace::new();
    let mut count = 0;
    for p in PROFILES {
        let a = case(p, 0);
        let data = std::fs::read_to_string(format!(
            "{}/../test/reject/{}.txt",
            env!("CARGO_MANIFEST_DIR"),
            p.degree()
        ))
        .unwrap();
        for line in data.lines() {
            let [rule, chain, raw] = line.split('|').collect::<Vec<_>>().try_into().unwrap();
            let mut key = a.key.clone();
            let mut sender = 1;
            let raw = hex(raw);
            count += 1;
            match rule {
                "sender binding" => sender = 2,
                "key length" => {
                    key.pop();
                }
                "key residue" => key[0] = Q,
                "missing key" => sender = 0, // registration for record's sender unavailable
                _ => {}
            }
            let Ok(chain) = <[u8; 32]>::try_from(hex(chain)) else {
                assert_eq!(rule, "context length");
                continue;
            };
            let Ok(c) = Context::new(p, chain, sender, &key) else {
                assert!(matches!(rule, "key length" | "key residue"));
                continue;
            };
            let result = ws.verify(&c, &raw);
            assert!(result.is_err(), "{p:?} {rule}");
            if rule == "unnecessary hint" {
                assert_eq!(result.err(), Some(Error::Noncanonical));
            }
        }
    }
    assert_eq!(count, 83);
}

#[test]
fn sampler_boundary() {
    let mut ws = Workspace::new();
    for p in PROFILES {
        let mut a = case(p, 2);
        let mut buf = [0xaa; 8];
        assert!(matches!(
            ws.prepare(&a.c, a.m, &[0; MAX_BODY + 1], &a.salt),
            Err(Error::Length)
        ));
        assert!(matches!(
            ws.prepare(&a.c, a.m, &[], &[Q; 15]),
            Err(Error::Salt)
        ));
        let ready = ws.prepare(&a.c, a.m, &a.body, &a.salt).unwrap();
        assert_eq!(ready.finish(&a.s1, &a.s2, &mut buf), Err(Error::Output));
        a.s1[0] += 1;
        let ready = ws.prepare(&a.c, a.m, &a.body, &a.salt).unwrap();
        assert_eq!(ready.finish(&a.s1, &a.s2, &mut buf), Err(Error::Equation));
        a.s1.fill(i16::MIN);
        let ready = ws.prepare(&a.c, a.m, &a.body, &a.salt).unwrap();
        assert_eq!(ready.finish(&a.s1, &a.s2, &mut buf), Err(Error::Norm));
        assert_eq!(buf, [0xaa; 8]);
    }
}
#[test]
fn corrupt_and_reuse() {
    let mut ws = Workspace::new();
    for p in PROFILES {
        for i in 0..20 {
            let mut a = case(p, i);
            for j in 0..10 {
                let k = j * (a.record.len() - 1) / 9;
                a.record[k] ^= 1 << (j % 8);
                assert!(ws.verify(&a.c, &a.record).is_err());
                a.record[k] ^= 1 << (j % 8);
                assert!(ws.verify(&a.c, &a.record[..k]).is_err());
            }
            assert!(ws.verify(&a.c, &a.record).is_ok());
        }
    }
}

#[cfg(feature = "grid-salt")]
#[test]
fn grid_records() {
    use hbmr::Mode;
    fn words<'a>(data: &mut &'a [u8], count: usize) -> impl Iterator<Item = u16> + 'a {
        let (left, right) = data.split_at(2 * count);
        *data = right;
        left.as_chunks::<2>()
            .0
            .iter()
            .copied()
            .map(u16::from_le_bytes)
    }

    let mut ws = Workspace::new();
    let mut dst = [0; MAX_RECORD];
    for p in PROFILES {
        let a = case(p, 0);
        assert_eq!(ws.verify_grid(&a.c, &a.record).err(), Some(Error::Header));
        for m in Mode::ALL {
            let n = p.degree();
            let cap = p.grid_capacity(m);
            let path = format!(
                "{}/grid-salt/vectors/{}-{}.bin",
                env!("CARGO_MANIFEST_DIR"),
                n,
                m as u8
            );
            let data = std::fs::read(path).unwrap();
            let (body, mut record) = data.split_at(cap + 1);
            let rho: Vec<_> = words(&mut record, p.salt_len()).collect();
            let target: Vec<_> = words(&mut record, n).collect();
            let s1: Vec<_> = words(&mut record, n).map(|x| x as i16).collect();
            let s2: Vec<_> = words(&mut record, n).map(|x| x as i16).collect();
            let ready = ws.prepare_grid(&a.c, m, body, &rho).unwrap();
            assert_eq!(ready.target(), target);
            let len = ready.finish(&s1, &s2, &mut dst).unwrap();
            assert_eq!(&dst[..len], record);
            let v = ws.verify_grid(&a.c, record).unwrap();
            assert_eq!((v.prefix, v.overflow), body.split_at(cap));
            assert_eq!(v.mode, m);
            assert_eq!(v.salt, rho);
            assert_eq!(v.s1, s1);
            assert_eq!(v.s2, s2);
            assert_eq!(ws.verify(&a.c, record).err(), Some(Error::Header));
            dst[3] = b'4';
            assert!(ws.verify(&a.c, &dst[..len]).is_err());
            dst[3] = b'5';
            assert!(ws.verify_grid(&a.c, &dst[..len - 1]).is_err());
            assert!(ws.verify_grid(&a.c, &dst[..len + 1]).is_err());
            for pos in [8, 9, 10, 11, 12, len / 2, len - 1] {
                dst[pos] ^= 1;
                assert!(ws.verify_grid(&a.c, &dst[..len]).is_err());
                dst[pos] ^= 1;
            }
            let mut bad = rho;
            bad[0] = Q;
            assert!(matches!(
                ws.prepare_grid(&a.c, m, body, &bad),
                Err(Error::Salt)
            ));
        }
    }
}
