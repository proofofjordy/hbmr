# Grid salt for HBMR · Rust experiment

**Keep v4 as the default.** Grid salt is worth considering for short records with a tight byte budget. It typically saves about 18 bytes for Falcon-512 and 28 for Falcon-1024 when the prefix fits. Once both versions overflow in mode 11, the mean difference is below one byte.

![Difference in mean record length by profile](savings.svg)

Lines show the estimate using keys 1–4. Dots show measured means on keys 5–8. The plot focuses on the capacity transitions. The [full table](policy.csv) extends to 65,535 bytes.

## What changed

The implementation follows the [experimental Lean packing rule](../../proofs/experimental/). Enable `grid-salt` and use `Profile::grid_capacity`, `Workspace::prepare_grid`, `Prepared::finish` and `Workspace::verify_grid`. The default v4 methods keep their existing wire format. Both paths use fixed buffers, the same NTT and rANS tables, and the full canonical re-encoding check.

This trial makes additional design choices beyond the packing proof.

- Use HBM5 magic and HBMR5/H1, HBMR5/H2 and HBMR5/M2 domains. Keep the v4 header fields, M₂ structure and H₁ input order, including the separately packed salt. No version fallback.
- Rank the original salt in base 12289 and put 204 or 327 bits before the prefix length, body and zero padding. Reject ranks ≥ q^γ. The grid now occupies n − λ coordinates. H₂ masks just the grid points, including the embedded salt. Transmit only the first λ coefficients of s₁ directly. Hint and lift indices span the entire new suffix.
- Use the v4 stream bound formula with t = λ and d = n − λ. This gives 4,176 and 8,352 bytes. The existing MAX_RECORD suffices. Enabling the feature increases the workspace payload buffer by 15 bytes.

The proof covers the salt packing. The changed target, transcript and security reduction still need review. Use public research inputs only.

## Results

Mean complete record bytes on 128 held-out pairs per length. Each version chooses a mode using the public length before sampling. A negative saving means v5 was larger.

| Profile | Body | v4 mode | v5 mode | v4 | v5 | Saved |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 512 | 128 | 01 | 01 | 658.6 | 640.6 | 18.0 |
| 512 | 200 | 10 | 10 | 663.8 | 646.1 | 17.6 |
| 512 | 250 | 10 | 10 | 677.1 | 677.5 | −0.3 |
| 512 | 280 | 10 | 11 | 706.4 | 693.5 | 12.9 |
| 512 | 300 | 11 | 11 | 713.3 | 713.5 | −0.2 |
| 1024 | 128 | 00 | 00 | 1299.4 | 1270.4 | 29.0 |
| 1024 | 350 | 01 | 10 | 1299.3 | 1282.3 | 17.1 |
| 1024 | 450 | 10 | 10 | 1310.4 | 1281.5 | 28.9 |
| 1024 | 512 | 10 | 10 | 1342.4 | 1343.5 | −1.1 |
| 1024 | 573 | 11 | 11 | 1403.1 | 1376.5 | 26.6 |
| 1024 | 600 | 11 | 11 | 1404.5 | 1404.1 | 0.3 |

The mode-11 tradeoff explains why the benefit disappears. In Falcon-512, v5 saves 16.13 bytes of header plus entropy stream but moves 16 more body bytes into overflow. For Falcon-1024 the corresponding figures are 25.84 and 26. In a fixed lower mode, grid salt can cost several extra bytes after overflow. For example, Falcon-1024 mode 00 loses 35 bytes of capacity for a 28.39-byte stream saving.

### Rust time

Apple M5 Pro, macOS arm64, Rust 1.100.0, release flags from Cargo.toml. Across four modes and eight tested lengths through 1,024 bytes, the median of the per-cell changes was as follows.

| Profile | Prepare + finish | Verify |
| --- | ---: | ---: |
| 512 | +1.32% | +1.64% |
| 1024 | +1.00% | +1.55% |

Each cell uses eight public fixtures, one per key. For each fixture warm up 10 calls, time 15 batches of 32 calls and take the median per-call time. [Timings](timings.csv) report the median across keys in ns, including separate 65,535-byte results. The run was serial with alternating version order. These small differences can vary by build, load and CPU. Timing excludes key setup, sampling, salt and body generation, I/O and the driver. It gives no side-channel assurance.

### Measurement design

- [Sizes](sizes.csv) cover 241,664 verified records across two profiles, four modes, two versions, 59 lengths per profile and 256 trials per combination. Each length includes 32 trials for each of eight deterministic public keys. Inputs cover both sides of every capacity. The same body and key are used across modes and versions, with separate salts and sampler seeds for each target. There was one norm retry, with fresh salt and randomness. No size retries.
- The existing public v4 harness supplies preimages for the actual Rust targets. Rust checks the norm and equation, encodes, verifies and compares the exact body, mode, salt and both integer polynomials. The Python driver independently checks 944 targets on the first key and trial. It uses big integers and bit strings. The eight [regression vectors](vectors/) store that registration's capacity-plus-one body, salt, target, s₁, s₂ and record in order. Numeric arrays use little-endian 16-bit words. The registration comes from the first v4 KAT for each profile.
- [Fixed modes](fixed.csv) pool header and stream lengths after subtracting exact overflow. The selection rule minimizes rounded average header + stream length from keys 1–4 plus exact overflow, breaking ties toward the lower mode. [Policy results](policy.csv) use only keys 5–8. Savings are computed before rounding. The approximate 95% half-width is 1.96 sample standard errors of the paired differences, conditional on these test keys. Treat sub-byte differences cautiously. No workload frequency distribution is assumed.

## Reproduce

From the Rust crate directory, the offline checks require only Cargo and the committed vectors.

```sh
cargo test --locked --release --features grid-salt
```

For fresh measurements, set RELEASE to the extracted HBMR-v4-reference.zip package named in the v4 spec. The external harness uses the unmodified Falcon 20211101 sources. Build the two public test adapters on a little-endian host. The driver uses Python 3.9+ and the standard library. Keep the default Cargo target directory.

```sh
for n in 512 1024; do
  sh "$RELEASE/$n/build.sh" "$RELEASE/Falcon-impl-20211101"
done
cargo build --locked --release --features grid-salt --example grid_bench
python3 grid-salt/run.py "$RELEASE" > samples.csv
python3 grid-salt/run.py "$RELEASE" --timed > times.csv
python3 grid-salt/analyze.py samples.csv times.csv
```

The last command regenerates the four summary CSVs and the chart. To recreate the regression inputs, run `python3 grid-salt/run.py "$RELEASE" --keys 1 --trials 1 --fixtures grid-salt/vectors` and redirect stdout to a scratch CSV.
