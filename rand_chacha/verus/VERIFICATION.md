# Verification of `rand_chacha`

`verus/` is a copy of `rand_chacha` 0.10.0 (`../src/`) annotated with specifications and proofs
for [Verus](https://github.com/verus-lang/verus) 0.2026.12.06.d8ac11a. In a normal build, the
`verus!` macro erases them, so the copy compiles to the same program as the original, except for
the replacements listed under "Changes to the code". Issues found in the original crate are in
ISSUES.md.

| check | result |
|---|---|
| `verus`, default features (`std`) | 259 verified, 0 errors |
| `verus`, no features | 259 verified, 0 errors |
| `verus`, all features (`std`, `serde`) | 259 verified, 0 errors |
| `verus`, big-endian code (`target_endian` swapped in a copy) | 261 verified, 0 errors |
| `verus --no-cheating` | rejects only the 6 trusted trait-method specifications in `src/trusted.rs` |
| `cargo test --all-features` (the original unit tests) | 14 passed; doctests 2 passed, 1 ignored |
| differential test, original vs verified copy | 800,000 calls, identical results |

The commands are described under "Reproducing".

## What is verified

- **ChaCha core** (`src/guts.rs`). `ChaCha::refill4` writes exactly the four ChaCha blocks at the
  current block position, and advances the 64-bit block counter by 4 (wrapping). The blocks are
  specified by a reference specification written after RFC 8439, section 2 (`quarter_round`,
  `column_round`, `diagonal_round`, `double_rounds`, `chacha_block`), for any number of double
  rounds. Also specified and verified: `ChaCha::new` (the key and nonce are read little-endian),
  `get_seed`, the block-position and nonce getters and setters, and `init_chacha_x` (HChaCha).
- **RNGs** (`src/chacha.rs`). Every `ChaCha8Rng`/`ChaCha12Rng`/`ChaCha20Rng` outputs the ChaCha
  keystream of its seed and stream, from its word position:
  - `next_u32` returns the keystream word at the position, and `next_u64` the next two words
    (little-endian).
  - `fill_bytes` writes the little-endian bytes of the next `ceil(len / 4)` words.
  - Each advances the position by the number of words it consumed, modulo 2^68.
  - `set_word_pos(p)` sets the position to `p mod 2^68`, and `set_stream` keeps the position.
  - `from_seed` starts at position 0 of stream 0, and `get_seed` returns the seed.

  `get_word_pos` is specified as exactly what it computes, which is the position only modulo
  2^68 (issue 1 in ISSUES.md).
- **Absence of errors.** No verified function overflows, indexes out of bounds or fails an
  assertion (`assert!`, `debug_assert!`, `assert_eq!`), given its precondition. `ChaCha::new`
  requires a nonce of 8 bytes or more (issue 3), and `set_stream` and the `TryRng` methods
  require the RNG invariant (see "Trusted base").
- **Replacements** (`src/simd.rs`, `src/block.rs`): verified against their own specifications,
  which the proofs above use.

## Changes to the code

`code_change_detection/changes_report.md` lists every difference, item by item, with an
explanation of each in `code_change_detection/approved_changes.json` (`agent_note`). In summary:

- **`ppv-lite86` → `src/simd.rs`.** `ppv-lite86` chooses at run time among SSE2, SSSE3, SSE4.1, AVX
  and AVX2 back-ends built on `unsafe` intrinsics, which Verus cannot verify. `src/simd.rs` is a
  verified scalar implementation with the same types, traits and methods, and the same semantics
  as `ppv-lite86`'s portable back-end. The generic ChaCha code is unchanged: `round`,
  `diagonalize`, `undiagonalize`, `refill_wide_impl`, `add_pos`, `d0123`, and the bodies of the
  dispatched functions. Each function that `dispatch!`/`dispatch_light128!` generated is written
  out as that macro expands for the portable back-end. The output is the same; the copy is slower
  (no SIMD), and the `std` feature no longer enables CPU-feature detection.
- **`rand_core::block::BlockRng` → `src/block.rs`.** This is a copy of rand_core 0.10.1's
  `BlockRng`, for `u32` words. Verus cannot access rand_core's private buffer field, nor reason
  about the iterator adapters in `fill_bytes`, which the copy rewrites as loops. If `rand_core`
  0.10.x changes `BlockRng`, the copy will not follow. The field holding it in `ChaChaXRng` is
  private, so the public API is unchanged.
- **Moved to `src/trusted.rs`, unchanged:** the `Debug` and `serde` implementations of the RNGs.
- **Smaller changes:**
  - `BUFBLOCKS`, `BUFSZ64` and `BUFSZ` are `exec const` blocks, so that Verus can prove
    `BUFSZ == 64`.
  - `init_chacha_x` is `#[allow(dead_code)]` (issue 2).
  - `Cargo.toml` drops `ppv-lite86` and adds `vstd`.

## Trusted base

Assumed, not verified:

- **`src/trusted.rs`: specifications of the external traits.** These are `rand_core`'s
  `Generator`, `SeedableRng`, `TryRng` and `TryCryptoRng`, plus `core::error::Error`, `AsRef` and
  `AsMut` (bounds only). Every implementation in this crate is verified against them.
  - `Generator::generate` is assumed to be a function of the generator's state.
  - `TryRng`'s methods are assumed to be called only on generators that satisfy their invariant
    (the buffer holds the keystream). Every constructor and `&mut self` method of the RNG types is
    verified to establish or preserve it, and the fields are private. A Verus type invariant
    would check this mechanically, but it requires the functions that mutate the fields to be
    `no_unwind`, and `vstd`'s specification of `copy_from_slice` is not.

  These are the six method specifications that `--no-cheating` rejects. They are written with
  `#[verifier::external_trait_specification]` and `#[verifier::external_trait_extension]`, which
  the trust-marker pattern of `detect_changes.py` does not match.
- **`src/trusted.rs`: unverified code.** This is the `Debug` and `serde` implementations, and the
  `Debug` and `Drop` implementations of the `BlockRng` copy.
- **`#[derive]` implementations.** These are `Clone`, `PartialEq`, `Eq` and `Debug`, plus `serde`'s
  `Serialize`/`Deserialize` on the abstract states, which `#[verifier::external_derive]` excludes
  from verification (also not matched by the trust-marker pattern). As a result, `ChaChaXRng::eq`
  is verified not to panic, but its result is not specified.
- **The toolchain:** `vstd`'s specifications of the standard library, Verus, Z3 and rustc.

`#[cfg(verus_keep_ghost)]` gates the modules that contain only specifications. A crate attribute
also applies only to verification builds. None of these affect a normal build.

## Reproducing

Prerequisites:

- Verus 0.2026.12.06.d8ac11a, with `verus` on `PATH`.
- The Rust toolchain that Verus uses, which `verus --version` shows
  (`1.100.1-x86_64-unknown-linux-gnu`). Install it with
  `rustup toolchain install 1.100.1-x86_64-unknown-linux-gnu`.
- `cargo`, and `python3` for the change detection.

Run all commands in `verus/` unless noted.

### 1. Build the dependencies

Verus runs its own rustc, so the libraries of the dependencies must be built with the same
toolchain. Naming the dependencies with `-p` makes cargo copy them to
`target/verus-deps/debug/`, where the `verus` commands below find them. One build serves all
configurations:

```sh
cargo +1.100.1-x86_64-unknown-linux-gnu build --target-dir target/verus-deps --all-features \
    -p rand_chacha -p rand_core -p serde -p serde_core -p serde_derive
```

This also does a normal build of the crate; `verus` uses its own `vstd`, not the one built here.

### 2. Verify

Default features (`std`):

```sh
verus src/lib.rs --crate-type=lib --crate-name=rand_chacha --edition=2024 \
    --cfg 'feature="std"' \
    --extern rand_core=target/verus-deps/debug/librand_core.rlib
```

No features:

```sh
verus src/lib.rs --crate-type=lib --crate-name=rand_chacha --edition=2024 \
    --extern rand_core=target/verus-deps/debug/librand_core.rlib
```

All features (`std`, `serde`):

```sh
verus src/lib.rs --crate-type=lib --crate-name=rand_chacha --edition=2024 \
    --cfg 'feature="std"' --cfg 'feature="serde"' \
    --extern rand_core=target/verus-deps/debug/librand_core.rlib \
    --extern serde=target/verus-deps/debug/libserde.rlib \
    -L dependency=target/verus-deps/debug
```

Each command ends with `verification results:: 259 verified, 0 errors`. Other Verus options can be
added to any of them, for example:

- `--verify-module guts`: one module (71 verified)
- `--verify-only-module chacha --verify-function '*set_word_pos*'`: one function (3 verified, one
  per RNG)
- `--time`: timing

`cargo verus verify [--no-default-features | --all-features]` also works, because `Cargo.toml`
keeps `[package.metadata.verus]`, but it is not needed.

### 3. The big-endian code

`add_pos` and `d0123` have big-endian variants, which are compiled out on a little-endian host. To
verify them, swap the `target_endian` attributes of `guts.rs` in a copy of `src/`, so that the
big-endian variants are the ones compiled, then verify the copy:

```sh
rm -rf target/verus-swapped-endian && mkdir -p target/verus-swapped-endian
cp -r src target/verus-swapped-endian/
sed -i -e 's/target_endian = "big"/target_endian = "@BIG@"/' \
       -e 's/target_endian = "little"/target_endian = "big"/' \
       -e 's/target_endian = "@BIG@"/target_endian = "little"/' \
       target/verus-swapped-endian/src/guts.rs
verus target/verus-swapped-endian/src/lib.rs --crate-type=lib --crate-name=rand_chacha \
    --edition=2024 --cfg 'feature="std"' \
    --extern rand_core=target/verus-deps/debug/librand_core.rlib
```

This ends with `verification results:: 261 verified, 0 errors`.

### 4. No assumptions in the verified code

```sh
grep -rnE '\bassume\(|\badmit\(|\baxiom\b|external_body|assume_specification|verifier::truncate' src/
```

This prints nothing. Then run the default-features `verus` command with `--no-cheating` added:

```sh
verus src/lib.rs --crate-type=lib --crate-name=rand_chacha --edition=2024 \
    --cfg 'feature="std"' \
    --extern rand_core=target/verus-deps/debug/librand_core.rlib \
    --no-cheating
```

It fails with six errors, all in `src/trusted.rs` (lines 72, 78, 89, 111, 118 and 125). These are
the trait-method specifications of the trusted base.

### 5. Tests and the differential test

```sh
cargo test --all-features
```

This runs the original unit tests, including the RFC 8439 vectors: 14 passed; doctests 2 passed.

`repro/difftest/main.rs` makes the same pseudo-random sequences of calls to every public method:
`next_u32`, `next_u64`, `fill_bytes`, `set_word_pos` (also near the end of the stream),
`set_stream`, the getters, `clone`, `==`, the serde round trip and `Debug`. It prints a digest per
sequence, then the reproduction of issue 1. It is built against the original crate
(`repro/difftest/original/`) and against this copy (`repro/difftest/verified/`), and the two
outputs are compared:

```sh
cargo run --release --quiet --manifest-path repro/difftest/original/Cargo.toml > target/difftest-original.txt
cargo run --release --quiet --manifest-path repro/difftest/verified/Cargo.toml > target/difftest-verified.txt
diff target/difftest-original.txt target/difftest-verified.txt && echo identical
```

`diff` prints nothing and the last command prints `identical`. Each output contains 4000 digests,
`calls: 800000`, and issue 1:

```
issue 1: a.get_word_pos() = 295147905179352825860
issue 1: b.get_word_pos() = 4
issue 1: same next output: true
issue 1: a == b: false
```

### 6. Changes from the original

Run from the crate root (`rand_chacha/`, the parent of `verus/`):

```sh
python3 code_change_detection/detect_changes.py src/ verus/
# 20 changed, 177 added, 4 trust marker, 18 moved, 3 macro
# 201 unreviewed, 0 stale approvals; report: code_change_detection/changes_report.md
```

It exits with status 1 until a human reviewer has approved each finding by filling in its
`reviewer` field in `code_change_detection/approved_changes.json`. Each entry carries an
`agent_note`, which the report shows as the explanation to check.
