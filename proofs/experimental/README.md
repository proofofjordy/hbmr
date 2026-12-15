# Grid salt experiment for a possible HBMR v5

[GridSalt.lean](GridSalt.lean) asks whether the original salt vector can share the message grid. The experiment keeps every canonical salt available. A uniform input on the original salt space maps one-to-one to the valid ranks. No reduction modulo the size of that space is used when decoding.

Read the salt as a big-endian base-12289 integer. Write its rank in the minimum fixed number of bits, then append the two-byte embedded length, the embedded body, zero fill and spare zero bits. Split across n − λ grid coordinates. Overflow travels separately. The decoder rejects ranks at or above q^γ and checks the exact packing and overflow.

| Profile | Salt bits | Mode 00 | Mode 01 | Mode 10 | Mode 11 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Falcon-512 | 204 | 95 B | 157 B | 219 B | 280 B |
| Falcon-1024 | 327 | 203 B | 326 B | 450 B | 573 B |

These are proven embedded body capacities. They say nothing about the distribution of compressed record lengths. The proposed layout would free the signer from sending γ more s₁ coefficients directly, while reducing embedded capacity and potentially increasing the hint cost.

- `rank_spec` and `unrank_spec` give a bijection between canonical salts and ranks below q^γ. `width_minimal` proves the two widths.
- `roundtrip` and `decode_iff` give exact symbol and overflow acceptance for fixed profile and mode.
- `points_injective` proves uniqueness of the salt and body given the grid points and overflow. `recover_packed` uses the masked tail equation for fixed mask and integer tail.

Run `../check.sh` from this directory. [Check.lean](Check.lean) exercises the largest salt, one-byte overflow and an out-of-range rank.

This experiment leaves the v4 protocol unchanged. A v5 proposal would still need a transcript and signing target, a security argument for the changed salt placement, a complete hint and wire codec, conformance vectors and measurements. The packing proof does not establish those properties.
