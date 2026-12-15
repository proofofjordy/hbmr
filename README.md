# HBMR for Falcon

HBMR (Hint-Based Message Recovery) puts the start of a message inside a Falcon-MRM signature. The verifier recovers that prefix from the signature, and any bytes that don't fit travel in the record as overflow. A compressed hint is added only when nearest-point decoding would recover the wrong symbols.

Over 8,192 full-capacity trials, mean signature overhead was 17–38% lower than padded Falcon-512 and Falcon-1024. Counting the message as well, whole records were 14–26% smaller on average, depending on profile and mode. A 296-byte message with a padded Falcon-512 signature is 962 bytes; in mode 11 the same message length averaged 709 bytes, 253 fewer. Table 1 of the [spec](HBMR-v4.txt) has the numbers for each mode.

[Rust reference](rust/) · [HBMR v4 paper (PDF)](HBMR-v4.pdf) · [Plain-text spec](HBMR-v4.txt) · [Test vectors](test/vectors/) · [Lean proofs](proofs/)

This is experimental. HBMR v4 needs a dedicated Falcon-MRM preimage interface and has its own wire format, so ordinary Falcon and FN-DSA signing APIs can't produce these records. It is not claimed to be production-ready, constant-time or certified.

## Running the tests

```sh
cd rust
cargo test --locked --release
cargo bench --locked --bench throughput
```

The tests replay public records for both profiles and all four modes, check the exact encoded bytes and reject malformed input. You don't need a signing key or Lean.

## Capacity

Maximum embedded prefix:

| Profile | Mode 00 | Mode 01 | Mode 10 | Mode 11 |
| --- | ---: | ---: | ---: | ---: |
| Falcon-512 | 117 B | 177 B | 237 B | 296 B |
| Falcon-1024 | 238 B | 358 B | 479 B | 599 B |

Longer bodies send the rest as authenticated overflow, up to 65,535 body bytes in total. Denser modes fit more but usually need more hint bytes.

## Who does what

- Registration is the application's job: bind a chain identifier and sender number to an authenticated public polynomial and profile. A record can't pick its own trusted key.
- To encode, start with a fresh salt and the body. The library builds the target, checks the integer pair from the external sampler against the norm and the equation, then writes the record. Norm rejection is the only reason to try again. Never retry to get a smaller record.
- To verify, the library recovers both integer polynomials, checks the transcript and compares against the canonical re-encoding before returning the body. Anyone can recover the body; replay protection is up to the application.

The [Rust guide](rust/README.md) covers the API, memory use and benchmarks. [test/](test/) has 40 known-answer records and 83 rejection cases. The [Lean model](proofs/) lists what is proved and what is still open. Key generation and the secret-key sampler are not in this repository.
