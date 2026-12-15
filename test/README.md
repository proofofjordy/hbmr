# HBMR v4 conformance data

The Rust tests and Lean replay share [40 public known answers](vectors/). For each degree, the index is five times the mode plus a length case. The cases cover empty, capacity minus one, capacity, capacity plus one and longer overflow. The last case in mode 11 uses the maximum body length.

Each file contains decimal fields in this order, one field per line. An empty body occupies an empty line.

```text
degree
mode
public polynomial
chain
body
s1
s2
record
salt
c1
mask
M2
packed M1
packed salt
```

Sender number 1 is implicit. The public [negative cases](reject/) were extracted from the v4 research harness. Each line contains the rule name, chain hex and record hex separated by vertical bars. Use the first known answer's public key for the selected profile. The context cases override registration as specified by their names. See [the Rust runner](../rust/tests/conformance.rs) for the exact setup. There are 41 cases for 512 and 42 for 1024.

The fixtures contain no signing keys.
