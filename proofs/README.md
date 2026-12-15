# HBMR v4 in Lean 4

The model covers deterministic encoding and recovery in [HBMR v4](../HBMR-v4.txt) for both profiles and all four modes. [Complete.lean](Complete.lean) connects the signing equation, the byte codec and the public verifier.

## Checking it

Run `./check.sh` from this directory with the pinned Lean 4.37.0 toolchain. The proofs use only core Lean. The script builds the dependencies, treats warnings as errors, reports the axioms of the main theorems and replays the public fixtures. Running `lean HBMR.lean` alone checks only the underlying model.

## Main results

- **Completeness.** For every valid witness, `wire_complete` proves that encoding succeeds and the verifier returns that exact witness. It discharges the encoder and parser premises of the lower-level `verify_complete`. The concrete rows, token count, stream bound and byte parser are part of the proof.
- **Canonical bytes.** `codec_exact` proves that exactly one byte string parses to the canonical record of a valid witness. `wire_iff` characterizes acceptance by validity and equality to the encoder output.
- **Direct verification.** `direct_equivalent` proves that `verifyDirect` and `verifyWire` agree on every byte string, including malformed input, for any oracle. The direct path keeps the parsed-record checks for the hint, lift, payload and signature. It omits the final byte re-encoding. The Rust reference still re-encodes. Removing that check in Rust would require establishing equivalence for the implementation.
- **Signing equation.** `wire_equation` gives s₁ + h·s₂ = target coefficient-wise modulo q for every accepted record. For the converse, `Oracle.Sized` requires the oracle to return the requested number of coordinates. Under this length contract, `valid_iff_preimage` characterizes validity by the equation, dimensions, canonical salt, body bound and norm. `preimage_roundtrip` recovers the original salt, both integer polynomials and the message. `authenticate_iff` gives the corresponding result for the public API.
- **Freshness.** `freshness_preserved` and `strong_freshness_preserved` transfer freshness relative to a query or response log. `fresh_from_signing_log` derives tuple freshness for the direct verifier from a log of encoded signing preimages.

Uniqueness is relative to (M₂, integer s₁, integer s₂). Multiple signatures can authenticate the same body. In profile 1 a ±q alternative can affect any coefficient, including s₂ and the s₁ prefix. Those two fields are sent as integers, so only the reconstructed tail needs a lift index. See `alternative_fits_iff` and Section 6 of the spec. Canonicalizing all coefficients by centering remains future work.

## Proof map

| File | What it establishes |
| --- | --- |
| [HBMR.lean](HBMR.lean) | Executable model, message injection, tie breaking, hint choice, exact lift recovery, parsed verification, one-step coding and tuple uniqueness |
| [Transcript.lean](Transcript.lean) | H₁ input bytes determine the canonical salt, M₁ and M₂ at fixed profile lengths |
| [Equation.lean](Equation.lean) | Both directions between the signing equation and the recovered-coordinate relation |
| [Allocator.lean](Allocator.lean) and [Tables.lean](Tables.lean) | Exact allocation with positive frequencies, including concrete coefficient and adaptive hint rows |
| [Stream.lean](Stream.lean) | Token count and emitted size bounds derived from the witness |
| [Inverse.lean](Inverse.lean) and [Paths.lean](Paths.lean) | Inverse rANS transitions, direct and escaped coefficients, repeated reads, adaptive hints and lift indices |
| [Fields.lean](Fields.lean) and [Framing.lean](Framing.lean) | Total tokenization, field order, state, exhaustion, header and overflow framing in both directions |
| [Complete.lean](Complete.lean) | End-to-end theorems for the concrete codec and verifiers |

## Scope and fixtures

The context supplies an authenticated registration. The oracle supplies hash-to-point outputs. The model constructs the transcripts. The proofs do not establish a probabilistic security reduction, hash or sampler security, side-channel resistance, or equivalence with Rust. Key generation and sampling are outside the model.

[Replay.lean](test/Replay.lean) checks the transcript, signing equation, exact encoded bytes and both verifiers on [40 known-answer records](../test/README.md). Each profile and mode covers five lengths, including the capacity boundary and overflow. The final mode-11 case reaches 65,535 bytes. Both verifiers also reject all 40 trailing-byte mutations and nine selected malformed records from the 83 shared rejection fixtures. The replay oracle supplies recorded outputs only on the expected inputs. [Check.lean](test/Check.lean) adds tie, lift and payload examples.

## Separate experiment

The [v5 grid-salt experiment](experimental/) studies a reversible packing of the original salt and body. The check script builds it separately. No v4 theorem imports it.
