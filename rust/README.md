# HBMR v4 Rust reference

[Spec](../HBMR-v4.txt) · [Public API](src/lib.rs) · [Record verification](src/wire.rs) · [Conformance tests](tests/conformance.rs)

This crate implements the HBMR layer for both profiles. The library is `no_std`, has no unsafe code and works in fixed-size buffers the caller owns. The build script, tests and benchmarks use `std`.

## Usage

1. Build a `Context` from the authenticated profile, 32-byte chain, sender number and canonical public polynomial. It checks dimensions and residues and caches the packed key and its negacyclic NTT, so build it once and share it across messages and workers.
2. Keep one `Workspace::new()` per in-flight operation. An output slice of `MAX_RECORD` bytes is always big enough; a smaller one may return `Error::Output`.
3. Call `Workspace::prepare` with the body and fresh uniform salt residues. Hand `Prepared::target()` to your Falcon-MRM sampler and pass its exact integer pair to `Prepared::finish`, which consumes the `Prepared` and returns the number of bytes written. On error the output buffer is left untouched.
4. Call `Workspace::verify` on one delimited record. On success the body is `Verified::prefix` followed by `Verified::overflow`. The prefix borrows from the workspace and the overflow from the input record. The recovered salt and integer polynomials are exposed too, for conformance tests.

You supply fresh, independent randomness. A new attempt, with fresh salt and sampler randomness, is allowed only after a sampler norm rejection or `Error::Norm` from `finish`. Any other error ends the operation. The API can't enforce this. It also does no key generation, secret sampling, key authentication or memory zeroing, so protect rejected samples and abandoned outputs yourself.

## Memory and speed

- On aarch64 macOS a workspace is 19,292 bytes and a context 3,880 bytes, not counting stack temporaries or your buffers. Workspace size doesn't depend on overflow length.
- [build.rs](build.rs) generates the integer models for both profiles and checks them against the SHA-256 digests in the spec. The coefficient lookup tables and hint rows take 3,424,528 bytes of read-only data across both profiles, plus 4,096 bytes of NTT roots.
- [rANS](src/rans.rs) uses direct coefficient lookup, sorted hint endpoints and at most two byte transfers per token. [Polynomial multiplication](src/ntt.rs) is a radix-2 NTT with Montgomery twiddles. [SHAKE256](src/transcript.rs) absorbs the transcript incrementally; its rejection sampling is the only loop with a variable, in theory unbounded, iteration count.
- Verification recomputes both flags and compares the regenerated header and entropy stream. The canonical split and padding checks already prove the overflow is the same borrowed slice, so no second body buffer is needed.

### Reproduce

```sh
cargo fmt --check
cargo clippy --locked --all-targets -- -D warnings
cargo test --locked
cargo test --locked --release
cargo bench --locked --bench throughput
```

Single run on an Apple M5 Pro, Rust 1.100.0, release profile with overflow checks, thin LTO and one codegen unit. Median microseconds per operation over 31 batches of 100 calls, on one warmed full-capacity record per mode:

| Profile | Operation | 00 | 01 | 10 | 11 |
| --- | --- | ---: | ---: | ---: | ---: |
| 512 | Prepare + finish | 12.53 | 12.01 | 13.53 | 13.49 |
| 512 | Verify | 14.91 | 14.80 | 19.75 | 20.95 |
| 1024 | Prepare + finish | 24.97 | 24.75 | 27.72 | 27.89 |
| 1024 | Verify | 30.34 | 30.50 | 41.27 | 44.03 |

The benchmark also prints batch p95 and maximum-body timings. Setup, randomness, sampling and file I/O are excluded. Reusing one public fixture keeps the numbers reproducible but says nothing about cold caches, concurrent load, secret-dependent timing or end-to-end signing cost.

## Optional grid-salt experiment

The [v5 comparison](grid-salt/) includes the Rust prototype, test vectors, record sizes and timings. Run `cargo test --locked --release --features grid-salt` to exercise both formats. The default API continues to use v4.
