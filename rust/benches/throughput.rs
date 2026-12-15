#[path = "../tests/common/mod.rs"]
mod common;
use common::{PROFILES, case};
use hbmr::{Context, MAX_RECORD, Workspace};
use std::{hint::black_box, mem::size_of, time::Instant};

fn time(mut f: impl FnMut()) -> (u128, u128) {
    let mut batches = [0; 31];
    for _ in 0..50 {
        f();
    }
    for x in &mut batches {
        let start = Instant::now();
        for _ in 0..100 {
            f();
        }
        *x = start.elapsed().as_nanos() / 100;
    }
    batches.sort_unstable();
    (batches[15], batches[29])
}
fn main() {
    println!(
        "Workspace {} B  Context {} B",
        size_of::<Workspace>(),
        size_of::<Context>()
    );
    println!("n mode body record | prepare+finish ns (median,p95) | verify ns (median,p95)");
    let mut ws = Workspace::new();
    let mut dst = [0; MAX_RECORD];
    for p in PROFILES {
        for i in [2, 7, 12, 17, 19] {
            let a = case(p, i);
            assert_eq!(a.key.len(), a.first.len() + a.mask.len());
            let encode = time(|| {
                let ready = ws.prepare(&a.c, a.m, black_box(&a.body), &a.salt).unwrap();
                let len = ready.finish(&a.s1, &a.s2, &mut dst).unwrap();
                black_box(&dst[..len]);
            });
            assert_eq!(&dst[..a.record.len()], a.record);
            let verify = time(|| {
                black_box(ws.verify(&a.c, black_box(&a.record)).unwrap());
            });
            println!(
                "{} {:?} {} {} | {:?} | {:?}",
                p.degree(),
                a.m,
                a.body.len(),
                a.record.len(),
                encode,
                verify
            );
        }
    }
}
