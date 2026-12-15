# HBMR v4 conformance data

The Rust tests and the Lean replay share [40 public known-answer records](vectors/). For each degree the file index is 5 × mode + length case, where the length cases are empty, capacity − 1, capacity, capacity + 1 and a longer overflow. The last mode-11 case uses the maximum body length.

Each file has one decimal field per line, in this order (an empty body is an empty line):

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

The sender number is always 1 and isn't stored.

The [negative cases](reject/) come from the v4 research harness: 41 for 512 and 42 for 1024. Each line is `rule|chain hex|record hex`. Use the public key from the first known-answer file for that profile; context cases override the registration as their names say. [The Rust runner](../rust/tests/conformance.rs) shows the exact setup.

No signing keys are included.
