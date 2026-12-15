use hbmr::{Context, Mode, Profile};
use std::{fs, str::FromStr};
pub struct Case {
    pub c: Context,
    pub m: Mode,
    pub body: Vec<u8>,
    pub s1: Vec<i16>,
    pub s2: Vec<i16>,
    pub record: Vec<u8>,
    pub salt: Vec<u16>,
    pub first: Vec<u16>,
    pub mask: Vec<u16>,
    pub key: Vec<u16>,
}
fn list<T: FromStr>(line: &str) -> Vec<T> {
    line.split_whitespace()
        .map(|x| x.parse().ok().unwrap())
        .collect()
}
pub fn case(p: Profile, i: usize) -> Case {
    let path = format!(
        "{}/../test/vectors/kat{}_{}",
        env!("CARGO_MANIFEST_DIR"),
        p.degree(),
        i
    );
    let data = fs::read_to_string(path).unwrap();
    let a: Vec<_> = data.lines().collect();
    let key = list(a[2]);
    let c = Context::new(p, list(a[3]).try_into().unwrap(), 1, &key).unwrap();
    Case {
        c,
        m: Mode::ALL[a[1].parse::<usize>().unwrap()],
        body: list(a[4]),
        s1: list(a[5]),
        s2: list(a[6]),
        record: list(a[7]),
        salt: list(a[8]),
        first: list(a[9]),
        mask: list(a[10]),
        key,
    }
}
pub const PROFILES: [Profile; 2] = [Profile::Falcon512, Profile::Falcon1024];
