# HBMR v4 Rust reference

[Specification](../HBMR-v4.txt) · [Public API](src/lib.rs) · [Record verification](src/wire.rs) · [Conformance tests](tests/conformance.rs)

This crate implements the HBMR layer for both profiles. The library is `no_std`, forbids unsafe Rust and uses fixed-size, caller-owned storage. The host build script, tests and benchmarks use the standard library.

## Calling the codec

1. Create a `Context` from the authenticated profile, 32-byte chain, sender number and canonical public polynomial. Reuse it across messages and workers. The constructor checks dimensions and residues and caches the packed key and its negacyclic NTT.
2. Reserve one `Workspace::new()` per in-flight operation. Supply an output slice of `MAX_RECORD` bytes for a universal upper bound. A smaller buffer can return `Error::Output`.
3. Pass a body and fresh uniform salt residues to `Workspace::prepare`. Give `Prepared::target()` to an external Falcon-MRM sampler. Pass its exact integer pair to the consuming `Prepared::finish`. The result is the number of bytes written. On error the output buffer is untouched.
4. Pass one delimited record to `Workspace::verify`. On success the body consists of `Verified::prefix` followed by `Verified::overflow`. The prefix borrows workspace memory. Overflow borrows the original record. The recovered salt and integer polynomials are also available for conformance testing.

The caller supplies fresh independent randomness. Only sampler norm rejection or `Error::Norm` during completion allows a new attempt with fresh salt and sampler randomness. Other errors terminate the operation. The API cannot enforce caller retry policy. It performs no key generation, secret sampling, key authentication or memory erasure. Protect rejected samples and abandoned outputs.

## Storage and performance

- The measured sizes on aarch64 macOS are 19,292 bytes per workspace and 3,880 bytes per context, excluding call-stack temporaries and caller buffers. A workspace never grows with the overflow length.
- [build.rs](build.rs) generates the two integer models and verifies the specification's SHA-256 digests. The coefficient lookup tables and hint rows use 3,424,528 bytes of read-only data across the two profiles. The NTT uses another 4,096 bytes of roots.
- [rANS](src/rans.rs) uses direct coefficient lookup, sorted hint endpoints, and at most two byte transfers per token. [Polynomial multiplication](src/ntt.rs) uses a radix-2 NTT with Montgomery twiddles. [SHAKE256](src/transcript.rs) absorbs the transcript incrementally. Only its rejection sampling has variable, theoretically unbounded iteration count.
- Verification recomputes both flags and compares the regenerated header and entropy stream. The canonical split and padding checks establish that the overflow is the same borrowed slice, avoiding a second body buffer.

### Reproduce

```sh
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
cargo test --locked --release
cargo bench --locked --bench throughput
```

One run on Apple M5 Pro, Rust 1.100.0, release profile with overflow checks, thin LTO and one codegen unit. Values are median microseconds per operation over 31 batches of 100 calls, using one warmed full-capacity record per mode.

| Profile | Operation | 00 | 01 | 10 | 11 |
| --- | --- | ---: | ---: | ---: | ---: |
| 512 | Prepare + finish | 12.53 | 12.01 | 13.53 | 13.49 |
| 512 | Verify | 14.91 | 14.80 | 19.75 | 20.95 |
| 1024 | Prepare + finish | 24.97 | 24.75 | 27.72 | 27.89 |
| 1024 | Verify | 30.34 | 30.50 | 41.27 | 44.03 |

The harness also prints batch p95 and maximum-body measurements. Setup, randomness, sampling and file I/O are excluded. Reusing a public fixture is for reproducible measurement only. These figures do not characterize cold caches, concurrent load, secret-dependent timing or full signing performance.
