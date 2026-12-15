"""Drive the Rust codec with the existing public-test-only v4 sampler bridge."""
import argparse
import csv
import ctypes as ct
import itertools
import multiprocessing as mp
import subprocess
import sys
from hashlib import shake_256
from pathlib import Path
from struct import pack, unpack

Q = 12289
ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "target/release/examples/grid_bench"
FIELDS = "n key trial body mode version capacity overflow bytes hint retries encode_ns verify_ns".split()


def xof(label, size=48):
    return shake_256(label).digest(size)


def residues(label, count):
    out = []
    size = 4 * count
    while len(out) < count:
        words = unpack(f">{size//2}H", xof(label, size))
        out = [x % Q for x in words if x < 5 * Q]
        size *= 2
    return out[:count]


def packed(xs):
    bits = "".join(f"{x:014b}" for x in xs)
    return int(bits + "0" * (-len(bits) % 8), 2).to_bytes((len(bits)+7)//8, "big")


def target(profile, chain, key, sender, mode, body, rho, version):
    # Independent bit-string model. Never read a Rust-generated grid or mask.
    n, lam, gamma, width = params(profile)
    v5 = version == 5
    d = n - lam - (0 if v5 else gamma)
    k = mode + 2
    cap = capacity(profile, version, mode)
    prefix, ov = body[:cap], body[cap:]
    rank = 0
    for x in rho:
        rank = rank * Q + x
    bits = f"{rank:0{width}b}" if v5 else ""
    bits += f"{len(prefix):016b}" + "".join(f"{x:08b}" for x in prefix)
    bits = bits.ljust(d*k, "0")
    points = [int(bits[i:i+k], 2)*Q//(1 << k) for i in range(0, d*k, k)]
    tag = f"HBMR{version}/".encode()
    pid = bytes([profile])
    m2 = tag + b"M2" + pid + chain + packed(key) + pack(">IBH", sender, mode, len(ov)) + ov
    first = residues(tag + b"H1" + pid + packed(rho) + packed(points) + m2, lam)
    mask = residues(tag + b"H2" + pid + packed(first), n-lam)
    msg = points if v5 else rho + points
    return pack(f"<{n}H", *first, *((x+y) % Q for x, y in zip(mask, msg)))


def params(profile):
    return [(512, 19, 15, 204), (1024, 38, 24, 327)][profile]


def capacity(profile, version, mode):
    n, lam, gamma, width = params(profile)
    d = n - lam - (gamma if version == 4 else 0)
    return (d*(mode+2) - (width if version == 5 else 0))//8 - 2


def lengths(profile, timed):
    if timed:
        return [0, 128, 200, 250, 300, 480, 600, 1024, 65535]
    sizes = {0, 16, 32, 64, 96, 100, 128, 150, 160, 175, 192, 200, 224, 235, 240,
             250, 256, 275, 295, 300, 320, 350, 375, 400, 448, 475, 480, 500, 512,
             550, 575, 600, 640, 768, 1024, 4096, 65535}
    for m, v in itertools.product(range(4), [4, 5]):
        cap = capacity(profile, v, m)
        sizes.update([cap-1, cap, cap+1])
    return sorted(sizes)


def run(job):
    release, profile, sender, trials, timed, fixtures = job
    n, _, gamma, _ = params(profile)
    lib = ct.CDLL(str(release / str(n) / "sampler.so"))
    word = ct.c_uint16 * n
    pair = ct.c_int16 * (2*n)
    lib.testkey.argtypes = [ct.c_char_p, word]
    lib.testkey.restype = None
    lib.attempt.argtypes = [ct.c_char_p, word, pair]
    lib.attempt.restype = ct.c_int
    label = b"HBMR4/test/" + bytes([profile])
    chain = xof(label + b"chain", 32)
    key = word()
    lib.testkey(xof(label + b"key" + pack(">I", sender)), key)
    rows = []
    with subprocess.Popen([BINARY], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        write, read = proc.stdin.write, proc.stdout.read
        write(bytes([profile, sender]) + chain + bytes(key))
        for length, trial in itertools.product(lengths(profile, timed), range(trials)):
            case = b"HBMR/grid-test/" + pack(">BBHH", profile, sender, length, trial)
            body = xof(case + b"body", length)
            for mode in range(4):
                versions = [4, 5] if (sender+trial+mode+length) % 2 else [5, 4]
                for version in versions:
                    cap = capacity(profile, version, mode)
                    for attempt in range(1000):
                        seed = case + pack(">BBH", mode, version, attempt)
                        rho = residues(seed + b"salt", gamma)
                        write(pack("<BBHB", version, mode, length, timed) + body + pack(f"<{gamma}H", *rho))
                        proc.stdin.flush()
                        c = read(2*n)
                        if sender == 1 and trial == 0:
                            if c != target(profile, chain, key, sender, mode, body, rho, version):
                                raise ValueError(f"target mismatch {n} {mode} {length} v{version}")
                        sig = pair()
                        ok = lib.attempt(xof(seed + b"preimage"), word.from_buffer_copy(c), sig)
                        if ok == 1:
                            write(b"\x01" + bytes(sig))
                            break
                        if ok != 0:
                            raise ValueError("unexpected sampler status")
                        write(b"\0")
                    else:
                        raise ValueError("too many norm rejections")
                    proc.stdin.flush()
                    size, enc, dec = unpack("<III", read(12))
                    record = read(size)
                    ov = max(0, length-cap)
                    if len(record) != size or int.from_bytes(record[9:11], "big") != ov:
                        raise ValueError("record framing")
                    if fixtures and sender == 1 and not trial and version == 5 and length == cap+1:
                        # The public test registration is shared with the v4 KATs.
                        path = fixtures / f"{n}-{mode}.bin"
                        path.write_bytes(body + pack(f"<{gamma}H", *rho) + c + bytes(sig) + record)
                    rows.append((n, sender, trial, length, mode, version, cap, ov, size,
                                 record[8] & 1, attempt, enc, dec))
        write(bytes(5))
        proc.stdin.flush()
        if proc.wait():
            raise RuntimeError("Rust codec failed")
    print(f"{n} key {sender} verified {len(rows)} records", file=sys.stderr, flush=True)
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("release", type=Path, help="v4 public harness directory with built sampler.so files")
    parser.add_argument("--timed", action="store_true")
    parser.add_argument("--fixtures", type=Path)
    parser.add_argument("--trials", type=int, default=32)
    parser.add_argument("--keys", type=int, default=8)
    args = parser.parse_args()
    if sys.byteorder != "little":
        parser.error("the C test bridge expects a little-endian host")
    if args.fixtures:
        args.fixtures.mkdir(parents=True, exist_ok=True)
    jobs = [(args.release.resolve(), profile, sender, 1 if args.timed else args.trials,
             args.timed, args.fixtures) for profile in range(2) for sender in range(1, args.keys+1)]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(FIELDS)
    with mp.Pool(1 if args.timed else min(8, len(jobs))) as pool:
        for group in pool.imap(run, jobs):
            writer.writerows(group)
