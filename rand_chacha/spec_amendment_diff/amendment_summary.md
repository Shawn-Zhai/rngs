# What the human-written specification contributed

This summarizes the amendment of Claude's verified specification of `rand_chacha` (`../verus/`) into
`../verus_fixed/`. The developer's own specification (`../verus_human_writtent_spec/`) was the
reference. It is compilable, but every body is `assume(false)`. Neither specification was assumed
correct. The full record is in [`../verus_fixed/ISSUES.md`](../verus_fixed/ISSUES.md) ("Issues in the
specifications"), the clause-by-clause diff in [`spec_diff_report.md`](spec_diff_report.md), and a
note on every change in [`amendment_notes.json`](amendment_notes.json). Links of the form
`verus/...` point to Claude's original code, and `verus_fixed/...` to the amended code.

## At a glance

- **Claude's specification had four flaws, and the developer's specification exposed all of them**
  (S1–S4 below, all fixed). Each one had passed Claude's own verification: a specification that is
  too weak still verifies.
- **The cipher itself is now cross-checked against an independent human model.** The developer's
  30 reference functions are copied verbatim, and 30 lemmas prove that they agree with Claude's
  model. No disagreement was found.
- **The executable code is unchanged.** `detect_changes.py` lists 205 changes, all reviewed. Every
  function now carries both specifications, and all of them verify: 356 verified, 0 errors.
- **Contract changes** (`spec_diff.py`):
  - 94 clauses added:
    - 77 restate the developer's clauses that already follow from Claude's;
    - 12 are guarantees Claude's contracts lacked;
    - 5 come from weakened preconditions.
  - 21 clauses removed. None was a lost guarantee: each is either kept under `old(self).wf() ==>`
    or replaced by a weaker precondition.
- **Comparison after the amendment** (`compare_specs.py`):
  - Claude's contracts imply the developer's for 50 of the 53 comparable functions. The 3
    exceptions are `try_fill_bytes`, whose developer contract cannot be proved as written (D1
    below).
  - In the other direction, Claude's contracts are stronger in 18 cases.

## 1. Mistakes in Claude's work found through the human-written specification

### S1. The position after output was known only modulo 2^68 (most important)

Claude's `try_next_u32`, `try_next_u64` and `try_fill_bytes` ensured only this, and `set_stream`
had the same kind of clause:

```rust
final(self).word_pos() % word_pos_modulus() == (old(self).word_pos() + 1) % word_pos_modulus()
```

But `get_word_pos` does not reduce its result. Claude had found this itself, as issue 1, a real bug
in the crate. So these clauses do not determine what `get_word_pos`, `==` or serialization return
after any output. A verified client could not prove that `from_seed(s)` followed by one `next_u32()`
gives `get_word_pos() == 1`.

The developer modeled the generator differently. Their specification tracks the **cursor**, the
block counter and the buffer's read index, from which `get_word_pos` computes its result:
`advance_cursor` for output, `seek_cursor` for `set_word_pos`, `stream_cursor` for `set_stream`.
That abstraction is exact where Claude's was only modular.

After the fix, issue 1 can be proved from the specification itself (`checks.rs`):

- seeking to 2^68 − 11 and reading 15 words gives `get_word_pos() == 2^68 + 4`;
- a serialization round trip does not give back an equal generator (`serde_round_trip`).

Before, Claude had found the bug but its specification could not express what it does.

Code:

- Before, the modular clauses: `try_next_u32` [verus/src/chacha.rs:672-679](../verus/src/chacha.rs#L672-L679),
  `try_next_u64` [verus/src/chacha.rs:690-699](../verus/src/chacha.rs#L690-L699), `try_fill_bytes`
  [verus/src/chacha.rs:710-720](../verus/src/chacha.rs#L710-L720), `set_stream` [verus/src/chacha.rs:801-809](../verus/src/chacha.rs#L801-L809).
  Issue 1 is in [verus/ISSUES.md](../verus/ISSUES.md), and the unreduced `get_word_pos` is at
  [verus/src/chacha.rs:740-742](../verus/src/chacha.rs#L740-L742).
- After, the developer's cursor functions: `seek_cursor`, `advance_cursor` and `stream_cursor`
  [verus_fixed/src/reference.rs:208-234](../verus_fixed/src/reference.rs#L208-L234). In the generator: `cursor`
  [verus_fixed/src/chacha.rs:848-851](../verus_fixed/src/chacha.rs#L848-L851) and `advance` [verus_fixed/src/chacha.rs:876-883](../verus_fixed/src/chacha.rs#L876-L883).
- After, the amended contracts: `try_next_u32` [verus_fixed/src/chacha.rs:1226-1241](../verus_fixed/src/chacha.rs#L1226-L1241),
  `try_next_u64` [verus_fixed/src/chacha.rs:1253-1270](../verus_fixed/src/chacha.rs#L1253-L1270), `try_fill_bytes`
  [verus_fixed/src/chacha.rs:1287-1306](../verus_fixed/src/chacha.rs#L1287-L1306), `set_word_pos`
  [verus_fixed/src/chacha.rs:1355-1366](../verus_fixed/src/chacha.rs#L1355-L1366), `set_stream` [verus_fixed/src/chacha.rs:1412-1426](../verus_fixed/src/chacha.rs#L1412-L1426).
- After, issue 1 proved from the specification: `issue_1` [verus_fixed/src/checks.rs:113-140](../verus_fixed/src/checks.rs#L113-L140)
  and `serde_round_trip` [verus_fixed/src/checks.rs:142-164](../verus_fixed/src/checks.rs#L142-L164).

### S2. A generator built `From` a core had an unspecified buffer

Claude's `From<ChaChaXCore> for ChaChaXRng` ensured only `r.wf()` and `r.chacha() == core.chacha()`.
That allows any read index consistent with the keystream, so the position and the next output were
unspecified. The developer stated that the buffer is empty: `r.cursor() == (core.spec_counter(), 64)`.
The fix adopts that clause, and `from_seed` now states its cursor too (`initialized`).

Code:

- `From`: before [verus/src/chacha.rs:846-849](../verus/src/chacha.rs#L846-L849), after [verus_fixed/src/chacha.rs:1476-1483](../verus_fixed/src/chacha.rs#L1476-L1483).
- `from_seed`: before [verus/src/chacha.rs:645-650](../verus/src/chacha.rs#L645-L650), after
  [verus_fixed/src/chacha.rs:1191-1198](../verus_fixed/src/chacha.rs#L1191-L1198).

### S3. `==` on the generators was unspecified

Claude had excluded the derived `PartialEq` from verification. Its own documentation said that `eq`
"is verified not to panic, but its result is not specified." The developer specified `eq`
(`self.index_ok() && other.index_ok() ==> r == self.same_abstract(other)`), and left commented-out
contracts for `ChaCha`'s `clone` and `eq`.

After the fix:

- the derived `PartialEq` implementations are verified against `PartialEqSpecImpl`s, for the
  generators, the cores, the serializable state, `ChaCha` and `vec128_storage`;
- removing the position comparison from the specification makes verification fail, so the derived
  code really is checked;
- the developer's commented-out `clone` and `eq` contracts now hold for the derived implementations;
- `lemma_clone` gives callers that a clone is equal to the original.

Code:

- Before:
  - `eq` without a contract: [verus/src/chacha.rs:860-868](../verus/src/chacha.rs#L860-L868);
  - the derives excluded from verification: [verus/src/chacha.rs:878-882](../verus/src/chacha.rs#L878-L882);
  - `==` left unspecified: [verus/src/chacha.rs:973-981](../verus/src/chacha.rs#L973-L981);
  - the admission: [verus/VERIFICATION.md:94](../verus/VERIFICATION.md#L94).
- After:
  - `eq`: [verus_fixed/src/chacha.rs:1494-1504](../verus_fixed/src/chacha.rs#L1494-L1504);
  - the derives: [verus_fixed/src/chacha.rs:1530-1532](../verus_fixed/src/chacha.rs#L1530-L1532);
  - the `PartialEqSpecImpl`s of the cores, generators and serializable state:
    [verus_fixed/src/chacha.rs:1636-1674](../verus_fixed/src/chacha.rs#L1636-L1674);
  - those of `vec128_storage` and `ChaCha`: [verus_fixed/src/guts.rs:179-207](../verus_fixed/src/guts.rs#L179-L207);
  - `lemma_clone`: [verus_fixed/src/chacha.rs:605-614](../verus_fixed/src/chacha.rs#L605-L614) and [verus_fixed/src/chacha.rs:926-936](../verus_fixed/src/chacha.rs#L926-L936).

### S4. The trusted base assumed more than needed

Claude's trusted specification of `rand_core::TryRng` required the full functional invariant `wf`
on all three methods. That is an unchecked assumption about every caller, including rand_core's own
`Rng` methods and user code.

The developer used no precondition and made the guarantees conditional (`old(self).wf() ==> ...`),
noting that trait implementations cannot add preconditions. Claude adopted that style:

- `try_next_u32` and `try_next_u64` are now verified for every state, with no assumption. This
  needed `BlockRng::next_word` to be verified without its `wf` precondition.
- The only remaining assumption is a valid read index (`index_ok`), for `try_fill_bytes`, which
  needs it (D1).

Code:

- The trusted `TryRng` specification: before [verus/src/trusted.rs:92-131](../verus/src/trusted.rs#L92-L131), after
  [verus_fixed/src/trusted.rs:92-127](../verus_fixed/src/trusted.rs#L92-L127).
- The invariant it assumes: before `wf` [verus/src/chacha.rs:954-959](../verus/src/chacha.rs#L954-L959), after `index_ok`
  [verus_fixed/src/chacha.rs:1627-1634](../verus_fixed/src/chacha.rs#L1627-L1634).
- `BlockRng::next_word`: before, requiring `wf` [verus/src/block.rs:262-267](../verus/src/block.rs#L262-L267); after, verified for
  every state [verus_fixed/src/block.rs:264-269](../verus_fixed/src/block.rs#L264-L269).

### Evidence

`src/checks.rs` is client code verified against the public specifications only. The three
assertions that show S1 to S3 cannot be proved from `../verus/`'s specifications (ISSUES.md):

- `get_word_pos() == 1` after `from_seed` and one `next_u32`;
- position 0 for a generator made `From` a new core;
- `from_seed(s) == from_seed(s)`.

With `../verus_fixed/`, they all verify: `exact_positions` [verus_fixed/src/checks.rs:22-46](../verus_fixed/src/checks.rs#L22-L46),
`from_core` [verus_fixed/src/checks.rs:48-59](../verus_fixed/src/checks.rs#L48-L59), `equality` [verus_fixed/src/checks.rs:61-72](../verus_fixed/src/checks.rs#L61-L72).
The clone and `==` checks are at [verus_fixed/src/checks.rs:74-111](../verus_fixed/src/checks.rs#L74-L111).

## 2. An independent check of the functional model

A specification can verify and still be wrong in the same way as its author's understanding. The
developer wrote an independent model of ChaCha:

- the quarter round with explicit rotations;
- column and diagonal rounds through permutation tables;
- the block function with feed-forward, and the four-block output `wide`;
- XChaCha key derivation and little-endian decoding;
- the cursor arithmetic.

Those 30 functions are copied verbatim into `src/reference.rs`. `compare_specs.py` confirms they
are identical to the developer's. The 30 lemmas in `src/equiv.rs` prove that they agree with
Claude's model, from the quarter rounds up to the keystream bytes, `ChaCha::new` and the XChaCha
setup.

Code:

- Claude's model in `verus/`:
  - `quarter_round` [verus/src/guts.rs:33](../verus/src/guts.rs#L33);
  - `double_rounds` [verus/src/guts.rs:64](../verus/src/guts.rs#L64);
  - `chacha_block` [verus/src/guts.rs:76](../verus/src/guts.rs#L76);
  - `keystream4` [verus/src/guts.rs:128](../verus/src/guts.rs#L128);
  - `keystream_word` [verus/src/chacha.rs:48](../verus/src/chacha.rs#L48).
- The developer's model, copied: [verus_fixed/src/reference.rs](../verus_fixed/src/reference.rs).
- The equivalence proofs: [verus_fixed/src/equiv.rs](../verus_fixed/src/equiv.rs).

**No functional disagreement was found.** That is itself a result: Claude's model of the cipher is
confirmed by an independent, human-written one. Also, every postcondition the developer wrote for
`guts.rs` and `chacha.rs` is now verified for the real code, with the preconditions adjusted as in
D1, D3 and D4 (section 3). In the developer's crate, all of them were only assumed.

## 3. Where the human-written specification was not adopted

The comparison went both ways. Four flaws in the developer's specification were found and handled
rather than copied:

- **D1.** `try_fill_bytes` with no precondition cannot be proved. With a bad read index and an
  empty buffer, it fails a `debug_assert!`. This is why `index_ok` is kept as the one trusted
  assumption: [verus_fixed/src/block.rs:336-339](../verus_fixed/src/block.rs#L336-L339) and [verus_fixed/src/trusted.rs:121-126](../verus_fixed/src/trusted.rs#L121-L126).
- **D2.** The developer's trusted `BlockRng` wrappers require `wf`, which their callers cannot
  provide.
- **D3.** `index_ok` cannot be established by callers, because no function ensures it. Fixed with
  the public lemma `lemma_wf_index_ok` [verus_fixed/src/chacha.rs:938-948](../verus_fixed/src/chacha.rs#L938-L948), and with
  `final(self).index_ok()` on the output methods (for example [verus_fixed/src/chacha.rs:1233](../verus_fixed/src/chacha.rs#L1233)).
- **D4.** The preconditions of `get_word_pos` and `set_word_pos` are unneeded, and were dropped:
  [verus_fixed/src/chacha.rs:1330-1334](../verus_fixed/src/chacha.rs#L1330-L1334) and [verus_fixed/src/chacha.rs:1355-1366](../verus_fixed/src/chacha.rs#L1355-L1366).

In 18 cases Claude's contract is stronger than the developer's: it holds for every state where
theirs is conditional or requires `index_ok`. Seven private SIMD helpers could not be compared,
because the developer replaced ppv-lite86's vector types with arrays.

## Takeaway

The human-written specification was most valuable as a **check on completeness**, not as a source
of correct clauses to copy.

Every flaw in Claude's work (S1–S4) had passed verification. Verification shows that the code meets
the specification, not that the specification says enough. The developer chose a different
abstraction: the observable cursor, where Claude used the internal state modulo the period. That
showed where Claude's contracts were too weak for any client to use.

The developer's specification had its own flaws (D1–D4). The benefit came from checking the two
against each other: both were compiled, compared with tools, and every difference was proved or
explained.
