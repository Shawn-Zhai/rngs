# Verification of `rand_chacha`

`verus_fixed/` is Claude Code's verification of `rand_chacha` 0.10.0 (`../verus/`), amended after
checking it against the developer's specification of the crate's functions
(`../verus_human_writtent_spec/`, which compiles but has `assume(false)` bodies). It is verified
with [Verus](https://github.com/verus-lang/verus) 0.2026.12.06.d8ac11a. The executable code is the
same as in `../verus/`; the specifications are stronger, and every function that the developer
specified carries both specifications, all verified. ISSUES.md lists the issues in the crate and,
under "Issues in the specifications", the mistakes found in both specifications.

| check | result |
|---|---|
| `verus`, default features (`std`) | 356 verified, 0 errors |
| `verus`, no features | 356 verified, 0 errors |
| `verus`, all features (`std`, `serde`) | 356 verified, 0 errors |
| `verus`, big-endian code (`target_endian` swapped in a copy) | 358 verified, 0 errors |
| `cargo verus verify` | 356 verified, 0 errors |
| `verus --no-cheating` | rejects only the 6 trait-method declarations in `src/trusted.rs`, of which 2 have contracts (4 in `../verus/`) |
| `cargo test --all-features` (the original unit tests) | 14 passed; doctests 2 passed, 1 ignored |
| differential test, original vs this copy | 800,000 calls, identical results |
| `detect_changes.py`, against `../verus/` | same findings with the same fingerprints, plus 4 `#[cfg(verus_keep_ghost)]` modules (3 declared in `src/lib.rs`, `eq_specs` in `src/guts.rs`) |

The commands are described under "Reproducing".

## Amendments to `../verus/`

Details and evidence are in ISSUES.md, "Issues in the specifications" (S1 to S5, D1 to D4).

- **Exact positions (S1, S2).** The generators have the developer's `cursor()` (the block counter
  and the buffer's read index, from which `get_word_pos` computes its result), and every method
  that changes it is specified with the developer's `advance_cursor`, `seek_cursor` and
  `stream_cursor`. In `../verus/`, positions after output and `set_stream` were specified only
  modulo 2^68, and `From<ChaChaXCore>` did not specify the buffer at all, so callers could not
  determine what `get_word_pos`, `==` and serialization return.
- **`==` (S3).** The derived `PartialEq` of the abstract state is verified against a
  `PartialEqSpecImpl` (only the `Debug` and `serde` derives are excluded from verification now),
  and `ChaChaXRng::eq` is specified. In `../verus/` its result was unspecified.
- **A smaller trusted base (S4, D1).** `rand_core::TryRng`'s trusted specification no longer
  requires the full invariant `wf` of every caller. `try_next_u32` and `try_next_u64` need no
  assumption; `try_fill_bytes` assumes only a valid read index (`index_ok`), without which it can
  panic in debug builds. The functional guarantees are conditional on `wf`, as in the developer's
  specification. `BlockRng::next_word` and `next_u64_from_u32` (`src/block.rs`) are verified for
  every state.
- **Derived `Clone` and `PartialEq`.** The derived `PartialEq` of the cores is verified against a
  specification (same seed, counter and stream), and so is `ChaCha`'s, against the developer's
  commented-out contract `r == self.same(other)`. A derived `Clone` gets no specification of its
  own; Verus states that the fields are clones. For `ChaCha` that gives the developer's
  commented-out contract `s.same(self)` directly. For the cores and the generators, whose fields
  are private (and, for the generators, include an array), the public lemma `lemma_clone` gives
  callers `clone == original`.
- **`index_ok` for callers (D3).** The public lemma `lemma_wf_index_ok` (`wf()` implies
  `index_ok()`), and `index_ok()` in the postconditions of the output methods, let callers use the
  developer's `index_ok`-conditional postconditions.
- **New files, none in a normal build:**
  - `src/reference.rs`: the developer's specification functions, copied unchanged.
  - `src/equiv.rs`: proofs that Claude's specification of the ChaCha core and the developer's agree.
  - `src/checks.rs`: verified client code that uses only the public specifications. Its simplest
    checks fail against `../verus/`.

## What is verified

- **ChaCha core** (`src/guts.rs`). Each function has Claude's specification, which gives the rows
  of the state (`refill4` writes `keystream4`, built from a block function written after RFC 8439,
  section 2), and the developer's, in terms of the seed, counter and nonce and the reference block
  function `wide`:
  - `ChaCha::new`: the seed is the key; the counter is 0, or the first nonce word shifted into the
    high half for 12-byte nonces; the nonce is the last 8 bytes.
  - `refill4`: the output is `wide(seed, nonce, counter, drounds)`, and the counter advances by 4
    (wrapping).
  - The getters and setters of the block position, nonce and seed.
  - The internal functions: `round`, `diagonalize` and `undiagonalize` (per block, against the
    developer's permutation tables), `add_pos`, `d0123` (little- and big-endian),
    `refill_wide_impl`, `refill_narrow_rounds`, `init_chacha`, `init_chacha_x` (HChaCha:
    `xchacha_seed`), `set_stream_param`, `get_stream_param`, `get_seed`, `read_u32le`.
- **The two specifications agree** (`src/equiv.rs`): the quarter rounds (`wrapping_add` and
  `rotate_left` against arithmetic modulo 2^32 and shifts), the rounds for any number of double
  rounds, the block function, `wide`, the keystream words and bytes, and the XChaCha key.
- **RNGs** (`src/chacha.rs`). For `ChaCha8Rng`, `ChaCha12Rng` and `ChaCha20Rng`, each method has
  the developer's specification and Claude's:
  - `from_seed`: `initialized(seed)`: the invariant, the seed, stream 0, and an empty buffer at
    counter 0.
  - `next_u32`, `next_u64`, `fill_bytes` (`TryRng`): never fail. From a generator with the
    invariant, they return the keystream words (`next_word_spec`, `next_u64_spec`) or bytes
    (`bytes_spec`) at the position. They advance the cursor by the number of words consumed
    (`advance_cursor`), and the position modulo 2^68 by the same number.
  - `get_word_pos`: what it computes (Claude's `word_pos()`), which is the developer's
    `spec_word_pos()`: the position only modulo 2^68, see issue 1.
  - `set_word_pos(p)`: cursor `seek_cursor(p)`, position `p mod 2^68`.
  - `set_stream`: cursor `stream_cursor(...)`, position reduced modulo 2^68, seed kept.
  - `get_stream`, `get_seed`, and `From<ChaChaXCore>`: an empty buffer at the core's counter.
  - `==`: same seed, stream and `get_word_pos`.
  - The conversions to and from the abstract state, which serialization uses.
  - The derived `PartialEq` of the cores: same seed, counter and stream. `lemma_clone`: a clone of
    a core or a generator is equal to it.

  Claude's invariant `wf` implies the developer's (`lemma_dev_wf`).
- **Absence of errors.** No verified function overflows, indexes out of bounds or fails an
  assertion (`assert!`, `debug_assert!`, `assert_eq!`), given its precondition. `ChaCha::new`
  requires a nonce of 8 bytes or more (issue 3), `set_stream` requires the RNG invariant, and
  `try_fill_bytes` a valid read index (see "Trusted base").
- **Replacements** (`src/simd.rs`, `src/block.rs`): verified against their own specifications,
  which the proofs above use.
- **Client code** (`src/checks.rs`), verified against the public specifications only:
  - exact positions after output, seeking and changing the stream;
  - a generator made `From` a core;
  - `==`, and clones (including the developer's commented-out contracts of `ChaCha`'s `clone` and
    `eq`);
  - issue 1, proved: `get_word_pos()` is 2^68 + 4 where the position is 4, the generators compare
    unequal, and the serde round trip does not give back an equal generator.

## Changes to the code

`verus_fixed/` makes no change to the executable code of `../verus/`: `detect_changes.py` reports
the same differences from the original crate, with the same fingerprints. The new modules
(`reference`, `equiv`, `checks`, and `eq_specs` in `guts.rs`) are declared with
`#[cfg(verus_keep_ghost)]` and are not in a normal build. One verification-only attribute was
added to Claude's code: `#[verifier::spinoff_prover]` on `u32x4x4_generic::shuffle_lane_words2301`
(`src/simd.rs`), whose proof exceeds the resource limit in the module's shared solver once
`vec128_storage` has a specification of `==` (alone, it needs the same as before). Compared with the original crate (`../src/`), the changes are those of `../verus/`:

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
  private, so the public API is unchanged. (The developer's specification keeps rand_core's
  `BlockRng` and trusts specifications of its methods instead; see D2 in ISSUES.md.)
- **Moved to `src/trusted.rs`, unchanged:** the `Debug` and `serde` implementations of the RNGs.
- **Smaller changes:**
  - `BUFBLOCKS`, `BUFSZ64` and `BUFSZ` are `exec const` blocks, so that Verus can prove
    `BUFSZ == 64`.
  - `init_chacha_x` is `#[allow(dead_code)]` (issue 2).
  - `Cargo.toml` drops `ppv-lite86` and adds `vstd`.

`detect_changes.py` exits with status 1 until a human reviewer approves each finding in an
approvals file (`code_change_detection/approved_changes.json`, which does not exist yet); see
"Reproducing".

## Trusted base

Assumed, not verified:

- **`src/trusted.rs`: specifications of the external traits.** These are `rand_core`'s `Generator`,
  `SeedableRng`, `TryRng` and `TryCryptoRng`, plus `core::error::Error`, `AsRef` and `AsMut` (bounds
  only). Every implementation in this crate is verified against them. Two of them state anything:
  - `Generator::generate` is a function of the generator's state (`generate_next`,
    `generate_output`). Both implementations, the cores, are verified to meet it, and the copy of
    `BlockRng` relies on it.
  - `TryRng::try_fill_bytes` is called only on values with a valid buffer index (`try_rng_inv`,
    which is `index_ok` for this crate's RNGs). Without it, an empty destination fails a
    `debug_assert!` (D1 in ISSUES.md). Every constructor and `&mut self` method of the RNG types
    is verified to establish or keep `index_ok`, and the fields are private. A Verus type invariant
    would check this mechanically, but it requires the calls that mutate the fields to be
    `no_unwind`, and `vstd` provides `no_unwind` for neither slice indexing nor `copy_from_slice`.
    `../verus/` assumed the full invariant `wf`, for all three `TryRng` methods.

  `--no-cheating` rejects the six method declarations of these trait specifications. They are
  written with `#[verifier::external_trait_specification]`, which the trust-marker pattern of
  `detect_changes.py` does not match.
- **`src/trusted.rs`: unverified code.** This is the `Debug` and `serde` implementations, and the
  `Debug` and `Drop` implementations of the `BlockRng` copy.
- **Derived implementations.** `Debug`, `Serialize` and `Deserialize` on the abstract states are
  excluded from verification (`#[verifier::external_derive(...)]`, also not matched by the
  trust-marker pattern). The other derived implementations are verified. `PartialEq`/`Eq` of the
  abstract states, the cores, `ChaCha` and `vec128_storage` are verified against specifications
  (`PartialEqSpecImpl`). For `Clone`, Verus states that the fields of the result are clones; with
  `lemma_clone`, a clone of a core or a generator is equal to it. The derived `Debug` of the RNGs
  has no specification.
- **The toolchain:** `vstd`'s specifications of the standard library, Verus, Z3 and rustc.

`#[cfg(verus_keep_ghost)]` gates the modules that contain only specifications, proofs and the
client checks. A crate attribute also applies only to verification builds. None of these affect a
normal build.

## Reproducing

Prerequisites:

- Verus 0.2026.12.06.d8ac11a, with `verus` on `PATH`.
- The Rust toolchain that Verus uses, which `verus --version` shows
  (`1.100.1-x86_64-unknown-linux-gnu`). Install it with
  `rustup toolchain install 1.100.1-x86_64-unknown-linux-gnu`.
- `cargo`, and `python3` for the change detection.

Run all commands in `verus_fixed/` unless noted.

### 1. Build the dependencies

Verus runs its own rustc, so the libraries of the dependencies must be built with the same
toolchain. Naming the dependencies with `-p` makes cargo copy them to `target/verus-deps/debug/`,
where the `verus` commands below find them. One build serves all configurations:

```sh
cargo +1.100.1-x86_64-unknown-linux-gnu build --target-dir target/verus-deps --all-features \
    -p rand_chacha -p rand_core -p serde -p serde_core -p serde_derive
```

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

Each command ends with `verification results:: 356 verified, 0 errors`. Other Verus options can be
added to any of them, for example:

- `--verify-module guts`: the ChaCha core (73 verified)
- `--verify-module equiv`: the agreement of the two specifications (41 verified)
- `--verify-module chacha`: the RNGs (134 verified)
- `--verify-module checks`: the client checks (10 verified)
- `--verify-only-module chacha --verify-function '*set_word_pos*'`: one function (3 verified, one
  per RNG)
- `--time`: timing

`cargo verus verify` also works (356 verified), because `Cargo.toml` keeps
`[package.metadata.verus]`.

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

This ends with `verification results:: 358 verified, 0 errors`.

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

It fails with six errors, all in `src/trusted.rs` (lines 72, 78, 89, 117, 119 and 121). These are
the trait-method declarations of the trusted base. Only those at lines 72 (`Generator::generate`)
and 121 (`TryRng::try_fill_bytes`) have contracts.

### 5. Tests and the differential test

```sh
cargo test --all-features
```

This runs the original unit tests, including the RFC 8439 vectors: 14 passed; doctests 2 passed.

`repro/difftest/main.rs` makes the same pseudo-random sequences of calls to every public method:
`next_u32`, `next_u64`, `fill_bytes`, `set_word_pos` (also near the end of the stream),
`set_stream`, the getters, `clone`, `==`, the serde round trip and `Debug`. It prints a digest per
sequence, then the reproductions of issues 1 and 6. It is built against the original crate
(`repro/difftest/original/`) and against this copy (`repro/difftest/verified/`), and the two
outputs are compared:

```sh
cargo run --release --quiet --manifest-path repro/difftest/original/Cargo.toml > target/difftest-original.txt
cargo run --release --quiet --manifest-path repro/difftest/verified/Cargo.toml > target/difftest-verified.txt
diff target/difftest-original.txt target/difftest-verified.txt && echo identical
```

`diff` prints nothing and the last command prints `identical`. Each output contains 4000 digests,
`calls: 800000`, and the reproductions:

```
issue 1: a.get_word_pos() = 295147905179352825860
issue 1: b.get_word_pos() = 4
issue 1: same next output: true
issue 1: a == b: false
issue 1: serialized: {"seed":[1,1,...,1],"stream":0,"word_pos":295147905179352825860}
issue 1: a == deserialize(serialize(a)): false
issue 1: deserialize(serialize(a)).get_word_pos() = 4
issue 6: ChaCha8Rng { rng: BlockRng { core: ChaChaXCore {}, .. } }
issue 6: ChaCha20Rng { rng: BlockRng { core: ChaChaXCore {}, .. } }
```

### 6. Changes from the original

Run from the crate root (`rand_chacha/`, the parent of `verus_fixed/`):

```sh
python3 code_change_detection/detect_changes.py src/ verus_fixed/
# 20 changed, 177 added, 8 trust marker, 18 moved, 3 macro
# 205 unreviewed, 0 stale approvals; report: code_change_detection/changes_report.md
```

It writes the report next to the script (use `--report FILE` and `--json FILE` to write it
elsewhere). It exits with status 1 until a human reviewer has approved each finding by filling in
its `reviewer` field in `code_change_detection/approved_changes.json`; `--template` adds unreviewed
entries to that file. The same command for `../verus/` reports 4 trust markers instead of 8, and
otherwise the same findings with the same fingerprints.
