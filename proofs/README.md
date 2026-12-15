# HBMR v4 in Lean 4

A Lean model of the deterministic encoding and recovery rules in the [HBMR v4 spec](../HBMR-v4.txt), for both Falcon-512 and Falcon-1024. It is research code, with no claim of production security or NIST approval.

## Checking it

Lean is pinned to 4.37.0 and the model imports only `Init`. From this directory, check just the main proof file, or run everything:

```sh
lean HBMR.lean
./check.sh
```

`check.sh` treats warnings as errors, prints the axioms the key theorems depend on, checks boundary examples and replays 40 records in Lean. Beyond the pinned toolchain it needs nothing: no Mathlib, Python, C compiler, network or signer.

## What is proved

| Theorem ([HBMR.lean](HBMR.lean) unless linked) | Claim |
| --- | --- |
| `payload_roundtrip`, `message_map_injective` | Prefix plus overflow gives back the body. In a fixed public context, the embedded and external messages together determine the mode and body. |
| `best_spec`, `accepted_hint` | On a tie the first minimum wins. An accepted record has the prescribed hint decision. |
| `lift_unique`, `lift_recovers`, `accepted_lift` | The norm allows at most one noncentral suffix value for 1024 and none for 512. The lift rule recovers the exact integer tail. |
| `verify_mkRecord`, `verify_sound` | Round trip and extraction for parsed records, using the base verifier's recovered-coordinate relation. |
| `Coding.readSymbol_push`, `Coding.rans_roundtrip` | One-step interval lookup and inversion, and arithmetic recovery for a known sequence of allowed intervals. |
| `wire_unique`, `direct_unique` | A fixed full Falcon-MRM tuple has at most one accepted encoding. A decoder that skips re-encoding must prove equivalence on all inputs. |
| [`wire_equation`](Equation.lean) | Every accepted byte record satisfies s₁ + h·s₂ = target mod q coefficient-wise, with the recovered salt. The lengths of the masked slices are handled explicitly. |
| [`hash1_input_injective`](Transcript.lean) | If both vectors are canonical with fixed lengths, the H₁ input bytes determine the salt, M₁ and M₂. This is about input formatting only. |
| [`Coding.rowFor_success`](Allocator.lean) | With positive total weight and a budget at least the alphabet size, allocation succeeds with an exact sum and all frequencies positive. |
| [`Coding.stream_guard`](Stream.lean) | For a valid witness, any successful tokenization passes the stream size guard. The token count is derived from the witness. |
| `freshness_preserved`, `strong_freshness_preserved` | Deterministic freshness implications for a query log and for a log of accepted responses. |

Uniqueness is relative to (M₂, integer s₁, integer s₂). It does not mean one signature per body or per residue mod q. In profile 1 the ±q ambiguity can hit any coefficient, s₂ and the s₁ prefix included. The prefix and s₂ are sent as integers, so only the reconstructed tail needs an explicit lift index. See `alternative_fits_iff` and Section 6 of the spec.

## What isn't

- The context fixes an authenticated registration, and an oracle supplies hash-to-point outputs. The model builds the input transcripts but assumes the hash primitive. There is no key generation or sampler.
- `verify_complete` at the byte level assumes the encoder succeeded and an honest record parsed correctly; both hypotheses are explicit. The unconditional uniqueness proof relies on the final byte comparison.
- `Coding.cdf_valid` checks the frequency rows that come out. The general allocation theorem hasn't yet been instantiated with the concrete weight arrays for every context, and composing the adaptive decoder through the full byte parser is still open.
- Nothing here proves Falcon-MRM secure, gives a probabilistic reduction, or covers side channels or equivalence with an implementation.

## Replay fixtures

[Replay.lean](test/Replay.lean) covers both profiles, four modes and five lengths per mode: empty, capacity − 1, capacity, overflow and the maximum body length. It compares the encoded bytes and recovered integer pair, then checks that appending a byte is rejected. It also runs nine malformed records from the shared rejection set, including redundant hints, nonzero padding, spare bits and lift errors. [Check.lean](test/Check.lean) adds tie, lift and payload examples.

The fixtures are public test data taken from the v4 reference package named in the spec; [test/README.md](../test/README.md) gives the file format. The sender is 1. The oracle returns the supplied outputs for the expected inputs, so these checks test HBMR, not SHAKE or the Falcon sampler.

The Python/C research harness lives outside this repository. No signing keys are included.
