# HBMR v4 in Lean 4

A core Lean model of the deterministic encoding and recovery rules in the [working HBMR v4 specification](../HBMR-v4.txt). Both Falcon-512 and Falcon-1024 profiles are covered. This is research software. It makes no production security or NIST approval claim.

## Check the model

The repository pins Lean 4.37.0. The model imports only `Init`. From the proofs directory with Lean available, run the first command for the proof file alone or the second for the full checks.

```sh
lean HBMR.lean
./check.sh
```

The full check treats warnings as errors, reports axiom dependencies for key theorems, checks boundary examples, and replays 40 records in Lean. No Mathlib, Python, C compiler, network service or signer is needed for replay once the pinned Lean toolchain is available.

## What the proofs establish

| Part of [HBMR.lean](HBMR.lean) | Claim |
| --- | --- |
| `payload_roundtrip`, `message_map_injective` | Prefix and overflow recover the body. For one fixed public context the pair of embedded and external messages determines the mode and body. |
| `best_spec`, `accepted_hint` | The first minimum wins a tie. An accepted record has the prescribed hint decision. |
| `lift_unique`, `lift_recovers`, `accepted_lift` | The norm permits at most one noncentral suffix value for 1024 and none for 512. The lift rule recovers the exact integer tail. |
| `verify_mkRecord`, `verify_sound` | Round trip and extraction at the parsed-record boundary, using the base verifier's recovered-coordinate relation. |
| `Coding.readSymbol_push`, `Coding.rans_roundtrip` | One-step interval lookup and inversion, and arithmetic recovery for a known sequence of allowed intervals. |
| `wire_unique`, `direct_unique` | A fixed full Falcon-MRM tuple has at most one accepted representation. A decoder that omits re-encoding must prove equivalence for all inputs. |
| `freshness_preserved`, `strong_freshness_preserved` | Deterministic freshness implications for a query log and a log of accepted responses. |

Uniqueness is relative to **(M₂, integer s₁, integer s₂)**. It does not imply one signature per body or per modular residue. Two lifts can satisfy the norm for the same residue. See `alternative_fits_iff` and Section 6.

## Proof boundary

- The context fixes an authenticated registration. The oracle supplies hash-to-point outputs. The model implements the input transcripts but assumes the external primitive. It has no key generation or sampler.
- `verify_complete` at the byte boundary is conditional on encoder success and correct parsing of an honest record. These hypotheses are explicit. The unconditional uniqueness proof uses the final byte comparison.
- `Coding.cdf_valid` checks returned frequency rows. Total success of the integer allocator and composition of the complete adaptive parser with the encoder remain open. The arithmetic stream-size result has an explicit token-count hypothesis.
- The model does not prove the security of Falcon-MRM, a probabilistic reduction, side-channel resistance, or implementation equivalence.

## Replay fixtures

[Replay.lean](test/Replay.lean) checks both profiles, four modes and five lengths per mode. The cases include empty, capacity minus one, capacity, overflow and the maximum body length. It compares the encoded bytes and recovered integer pair, then checks rejection after appending a byte. [Check.lean](test/Check.lean) adds tie, lift and payload examples.

Fixtures are public test data extracted from the v4 reference package described in the spec. Each file contains decimal fields, one per line, in this order: degree, mode, public polynomial, chain bytes, body, s1, s2, record bytes, salt, c1, mask, M2 bytes, packed M1 and packed salt. The sender is 1. The oracle replays supplied outputs on expected inputs. These checks exercise HBMR and do not validate SHAKE or the Falcon sampler.

The Python/C research harness is separate from this repository. No signing keys are included.
