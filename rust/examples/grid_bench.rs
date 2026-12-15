//! Public test data only. See grid-salt/run.py for the sampler driver.
//! Binary protocol integers use little endian. HBMR wire bytes are unchanged.
use hbmr::{Context, MAX_BODY, MAX_RECORD, Mode, Profile, Verified, Workspace};
use std::{
    hint::black_box,
    io::{self, Read, Write},
    time::Instant,
};

fn time(mut f: impl FnMut()) -> u32 {
    for _ in 0..10 {
        f();
    }
    let mut batches = [0; 15];
    for t in &mut batches {
        let start = Instant::now();
        for _ in 0..32 {
            f();
        }
        *t = (start.elapsed().as_nanos() / 32) as u32;
    }
    batches.sort_unstable();
    batches[7]
}

fn check(v: Verified<'_, '_>, m: Mode, body: &[u8], cap: usize, salt: &[u16], pair: &[i16]) {
    assert_eq!(v.mode, m);
    assert_eq!(body.split_at(cap.min(body.len())), (v.prefix, v.overflow));
    assert_eq!(v.salt, salt);
    assert_eq!(pair.split_at(pair.len() / 2), (v.s1, v.s2));
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut meta = [0; 2];
    input.read_exact(&mut meta)?;
    let p = [Profile::Falcon512, Profile::Falcon1024][meta[0] as usize];
    let mut chain = [0; 32];
    input.read_exact(&mut chain)?;
    let n = p.degree();
    let mut buf = [0; 4096];
    input.read_exact(&mut buf[..2 * n])?;
    let key: [u16; 1024] =
        core::array::from_fn(|i| u16::from_le_bytes([buf[2 * i], buf[2 * i + 1]]));
    let ctx = Context::new(p, chain, meta[1] as u32, &key[..n]).unwrap();
    let mut ws = Workspace::new();
    let mut msg = [0; MAX_BODY];
    let mut dst = [0; MAX_RECORD];
    let mut config = [0; 5];
    loop {
        input.read_exact(&mut config)?;
        let [version, mode, lo, hi, timed] = config;
        if version == 0 {
            break;
        }
        let m = Mode::ALL[mode as usize];
        let body = &mut msg[..u16::from_le_bytes([lo, hi]) as usize];
        input.read_exact(body)?;
        input.read_exact(&mut buf[..2 * p.salt_len()])?;
        let digits: [u16; 24] =
            core::array::from_fn(|i| u16::from_le_bytes([buf[2 * i], buf[2 * i + 1]]));
        let rho = &digits[..p.salt_len()];
        let mut target = [0; 2048];
        macro_rules! trial {
            ($prepare:ident, $verify:ident, $cap:ident) => {{
                let ready = ws.$prepare(&ctx, m, body, rho).unwrap();
                for (pair, x) in target.chunks_exact_mut(2).zip(ready.target()) {
                    pair.copy_from_slice(&x.to_le_bytes());
                }
                output.write_all(&target[..2 * n])?;
                output.flush()?;
                let mut status = [0];
                input.read_exact(&mut status)?;
                if status == [0] {
                    continue;
                } // External norm rejection.
                assert_eq!(status, [1]);
                input.read_exact(&mut buf[..4 * n])?;
                let pair: [i16; 2048] =
                    core::array::from_fn(|i| i16::from_le_bytes([buf[2 * i], buf[2 * i + 1]]));
                let (s1, s2) = pair[..2 * n].split_at(n);
                let len = ready.finish(s1, s2, &mut dst).unwrap();
                check(
                    ws.$verify(&ctx, &dst[..len]).unwrap(),
                    m,
                    body,
                    p.$cap(m),
                    rho,
                    &pair[..2 * n],
                );
                let (enc, dec) = if timed != 0 {
                    let enc = time(|| {
                        let r = ws.$prepare(&ctx, m, black_box(body), rho).unwrap();
                        let used = r.finish(s1, s2, &mut dst).unwrap();
                        black_box(&dst[..used]);
                    });
                    let dec = time(|| {
                        black_box(ws.$verify(&ctx, black_box(&dst[..len])).unwrap());
                    });
                    (enc, dec)
                } else {
                    (0, 0)
                };
                output.write_all(&(len as u32).to_le_bytes())?;
                output.write_all(&enc.to_le_bytes())?;
                output.write_all(&dec.to_le_bytes())?;
                output.write_all(&dst[..len])?;
                output.flush()?;
            }};
        }
        match version {
            4 => trial!(prepare, verify, capacity),
            5 => trial!(prepare_grid, verify_grid, grid_capacity),
            _ => panic!("unknown version"),
        }
    }
    Ok(())
}
