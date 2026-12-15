"""Aggregate only verified trials. Positive savings mean v5 is smaller."""
import csv
import math
import statistics as st
import sys
from collections import defaultdict
from pathlib import Path

OUT = Path(__file__).resolve().parent
samples, train, holdout, timing = (defaultdict(list) for _ in range(4))


def read(path):
    with open(path) as stream:
        for row in csv.DictReader(stream):
            yield tuple(map(int, row.values()))


def write(name, header, rows):
    with (OUT / name).open("w", newline="") as dst:
        writer = csv.writer(dst, lineterminator="\n")
        writer.writerow(header.split())
        writer.writerows(rows)


def r(x):
    return round(x, 3)


def spread(values):
    return round(1.96 * st.stdev(values) / math.sqrt(len(values)), 3)


for n, key, i, length, m, v, cap, ov, size, hint, retries, _, _ in read(sys.argv[1]):
    samples[n, length, m, v].append((size, hint, retries))
    if key <= 4:
        train[n, m, v, cap].append(size-ov)
    else:
        holdout[n, length, m, v].append((key, i, size))
    if ov != max(length-cap, 0):
        raise ValueError("wrong overflow")

for n, key, i, length, m, v, cap, ov, size, hint, retries, enc, dec in read(sys.argv[2]):
    timing[n, length, m, v].append((enc, dec))

if len(samples) != 944 or any(len(rows) != 256 for rows in samples.values()):
    raise ValueError("incomplete size run")
if len(timing) != 144 or any(len(rows) != 8 for rows in timing.values()):
    raise ValueError("incomplete timing run")

sizes = []
for k, data in sorted(samples.items()):
    sizes.append((*k, len(data), r(st.mean(x[0] for x in data)), sorted(data)[243][0],
                  sum(x[1] for x in data), sum(x[2] for x in data)))
write("sizes.csv", "n body mode version count mean_bytes p95_bytes hints retries", sizes)

# Predict mean wire size using just the length, rounded training average
# for header + stream, and exact overflow. Break ties toward the lower mode.
models = {k: round(st.mean(x)) for k, x in train.items()}


def mode(n, length, version):
    return min((base+max(0, length-cap), m)
               for (p, m, v, cap), base in models.items() if p == n and v == version)[1]


policy = []
for n, length in sorted({k[:2] for k in samples}):
    a, b = [mode(n, length, v) for v in (4, 5)]
    x = sorted(holdout[n, length, a, 4])
    y = sorted(holdout[n, length, b, 5])
    if [i[:2] for i in x] != [i[:2] for i in y] or len(x) != 128:
        raise ValueError("unpaired holdout")
    diff = [i[2]-j[2] for i, j in zip(x, y)]
    v4, v5 = (st.mean(item[2] for item in items) for items in (x, y))
    policy.append((n, length, a, b, len(diff), r(v4), r(v5), r(st.mean(diff)), spread(diff),
                   r(100*st.mean(diff)/v4)))
write("policy.csv", "n body v4_mode v5_mode pairs v4_bytes v5_bytes saved_bytes approx_95_halfwidth saved_pct", policy)
times = []
for k, values in sorted(timing.items()):
    enc, dec = zip(*values)
    times.append((*k, st.median(enc), st.median(dec)))
write("timings.csv", "n body mode version encode_ns verify_ns", times)

fixed = []
for (n, m, v, cap), base in sorted(models.items()):
    data = [x[0]-max(0, length-cap) for (p, length, j, ver), xs in samples.items()
            if (p, j, ver) == (n, m, v) for x in xs]
    fixed.append((n, m, v, cap, base, r(st.mean(data)), r(st.stdev(data))))
write("fixed.csv", "n mode version capacity train_bytes mean_excluding_overflow sd", fixed)


def graph():
    yield '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1000 550" font-family="Arial,sans-serif" fill="#162b40">'
    yield '<rect width="1000" height="550" fill="#f7fafb"/>'
    yield '<text x="32" y="39" font-weight="bold" font-size="25">Bytes saved by grid salt</text>'
    yield '<text x="32" y="66" font-size="16">Positive values favor v5. Each version selects a mode using only the message length.</text>'
    for n, top, limit, tick, color in [(512, 118, 350, 50, "#00776c"), (1024, 349, 700, 100, "#355cbe")]:
        def x(i):
            return round(74+880*i/limit, 1)

        def y(j):
            return round(top+139-j*4.3, 1)

        yield f'<text x="32" y="{top-16}" font-size="17" font-weight="bold" fill="{color}">Falcon-{n}</text>'
        for j in (0, 10, 20, 30):
            stroke = "#748497" if j == 0 else "#dce4ea"
            yield f'<path d="M74 {y(j)}H954" stroke="{stroke}"/>'
            yield f'<text x="56" y="{y(j)+5}" font-size="15" text-anchor="end">{j}</text>'
        for i in range(0, limit+1, tick):
            yield f'<text x="{x(i)}" y="{top+168}" font-size="15" text-anchor="middle">{i}</text>'
        def predict(i, v):
            return min(c+max(0, i-cap) for (p, _, ver, cap), c in models.items() if p == n and ver == v)
        values = [predict(i, 4)-predict(i, 5) for i in range(limit+1)]
        points = " ".join(f"{x(i)},{y(z)}" for i, z in enumerate(values)
                          if i in (0, limit) or values[i-1]+values[i+1] != 2*z)
        yield f'<polyline points="{points}" stroke="{color}" stroke-width="2" fill="none"/>'
        for row in policy:
            if row[0] == n and row[1] <= limit:
                yield f'<circle cx="{x(row[1])}" cy="{y(row[7])}" r="3.2" fill="{color}" stroke="white" stroke-width="0.8"/>'
    yield '<text x="514" y="541" text-anchor="middle" font-size="15">Body length in bytes</text></svg>'


(OUT / "savings.svg").write_text("\n".join(graph())+"\n")
