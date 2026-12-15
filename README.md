# HBMR for Falcon

**Hint-Based Message Recovery (HBMR)** embeds a message prefix in a Falcon-MRM signature. The verifier recovers the prefix from the signature and appends any overflow carried in the record. A compressed hint appears only when nearest-point decoding would recover the wrong symbols.

[**Rust reference implementation**](rust/) · [**HBMR v4 specification**](HBMR-v4.txt) · [Test vectors](test/vectors/) · [Supporting proofs](proofs/)

HBMR v4 is experimental. It uses a dedicated Falcon-MRM preimage interface and a distinct wire format. Ordinary Falcon and FN-DSA signing APIs cannot produce these records directly. The project makes no production readiness, constant-time or certification claim.

## Run the reference

From a checkout with Rust and Cargo installed, run

```sh
cd rust
cargo test --locked --release
cargo bench --locked --bench throughput
```

The tests replay public records for both profiles and all four modes, check exact encoded bytes and reject malformed inputs. They require no signing key or Lean installation.

## How much fits in a signature?

| Profile | Mode 00 | Mode 01 | Mode 10 | Mode 11 |
| --- | ---: | ---: | ---: | ---: |
| Falcon-512 | 117 B | 177 B | 237 B | 296 B |
| Falcon-1024 | 238 B | 358 B | 479 B | 599 B |

The table gives the maximum embedded prefix. Larger bodies carry their remaining bytes as authenticated overflow, up to 65,535 body bytes total. Denser modes fit more data and tend to require more hint bytes. [Table 1 of the specification](HBMR-v4.txt) reports measured record sizes from the original research harness.

## Implementation boundary

- **Registration** binds a chain identifier and sender number to an authenticated public polynomial and profile. A record cannot select a trusted key by itself.
- **Encoding** starts with a fresh salt and a body. Rust constructs the target, checks the externally sampled integer pair against the norm and equation, then emits the record. Only norm rejection permits another attempt. Never retry for a smaller record.
- **Verification** recovers both integer polynomials, checks the transcript and compares the canonical re-encoding before releasing the body. Recovery is public. Applications supply replay protection.

The [Rust guide](rust/README.md) covers the API, working memory and benchmarks. The [shared test data](test/) covers 40 known answers and 83 rejection cases. The [Lean model](proofs/) documents the mathematical results and remaining proof obligations. The secret-key sampler and key generation are outside this repository.
