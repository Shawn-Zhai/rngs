// Copyright 2018 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

//! The ChaCha random number generator.

// Verified copy: `BlockRng` is the verified copy in `crate::block` (rand_core's cannot be
// specified: its buffer is a private field); the `Debug` and `serde` implementations that
// `chacha_impl!` generated are in `trusted.rs`.
use crate::block::BlockRng;
use crate::guts::ChaCha;
use core::convert::Infallible;
use rand_core::block::Generator;
use rand_core::{SeedableRng, TryCryptoRng, TryRng};
use vstd::prelude::*;

verus! {

// NB. this must remain consistent with some currently hard-coded numbers in this module
const BUF_BLOCKS: u8 = 4;
// number of 32-bit words per ChaCha block (fixed by algorithm definition)
const BLOCK_WORDS: u8 = 16;

// =========================================================================== specification
//
// A ChaCha RNG outputs the ChaCha keystream of its key (the seed) and stream: word `pos` of the
// stream is word `pos % 16` of the ChaCha block with counter `pos / 16`. Positions are 68-bit
// (a 64-bit block counter) and wrap around.

/// 2^68, the number of words in a stream.
pub open spec fn word_pos_modulus() -> int {
    0x100000000000000000
}

/// A `u128` word position modulo 2^68.
pub open spec fn reduce_word_pos(pos: u128) -> int {
    pos as int % word_pos_modulus()
}

/// Word `pos` (modulo 2^68) of the keystream with `key` (8 words), `stream` and `drounds`
/// double rounds. (Opaque: the proofs below only unfold it where the ChaCha blocks are related
/// to it.)
#[verifier::opaque]
pub open spec fn keystream_word(key: Seq<u32>, stream: u64, drounds: nat, pos: int) -> u32 {
    let p = pos % word_pos_modulus();
    let block = (p / 16) as u64;
    crate::guts::chacha_block(
        crate::guts::chacha_constants() + key + seq![
            crate::simd::lo(block),
            crate::simd::hi(block),
            crate::simd::lo(stream),
            crate::simd::hi(stream),
        ],
        drounds,
    )[p % 16]
}

/// The keystream depends on the word position modulo 2^68.
pub proof fn lemma_keystream_word_mod(key: Seq<u32>, stream: u64, drounds: nat, p1: int, p2: int)
    requires
        p1 % word_pos_modulus() == p2 % word_pos_modulus(),
    ensures
        keystream_word(key, stream, drounds, p1) == keystream_word(key, stream, drounds, p2),
{
    reveal(keystream_word);
}

/// The buffer of a ChaCha block RNG (`results`, whose first word is the read index) holds the
/// keystream of the ChaCha state `st`: the four blocks before `st`'s block position. Words
/// from the read index on have not been output yet. (Opaque: revealed where it is established.)
#[verifier::opaque]
pub open spec fn buf_inv(buf: Seq<u32>, st: ChaCha, drounds: nat) -> bool {
    &&& buf.len() == 64
    &&& 1 <= buf[0] <= 64
    &&& forall|i: int|
        buf[0] <= i < 64 ==> #[trigger] buf[i] == keystream_word(
            st.key(),
            st.nonce(),
            drounds,
            st.block_pos().wrapping_sub(4) as int * 16 + i,
        )
}

/// The word position as `get_word_pos` computes it from the buffer and the ChaCha state.
/// (Modulo 2^68, it is the position of the next word; see `ISSUES.md` for when it is 2^68 or
/// more.)
pub open spec fn word_pos_of(buf: Seq<u32>, st: ChaCha) -> int {
    let offset = if buf[0] < 64 {
        buf[0] as int
    } else {
        0
    };
    let block = if offset != 0 {
        st.block_pos().wrapping_sub(4)
    } else {
        st.block_pos()
    };
    block as int * 16 + offset
}

/// One word of output (`BlockRng::step_view` for a ChaCha core): the buffer, the ChaCha
/// state and the word.
pub open spec fn chacha_step(buf: Seq<u32>, st: ChaCha, drounds: nat) -> (Seq<u32>, ChaCha, u32) {
    if buf[0] >= 64 {
        let block = st.keystream4(drounds);
        (block.update(0, 1u32), st.advanced4(), block[0])
    } else {
        (buf.update(0, (buf[0] + 1) as u32), st, buf[buf[0] as int])
    }
}

/// An array with the given words (for the specification of `Generator::generate_output`).
pub open spec fn array64(s: Seq<u32>, n: nat) -> [u32; 64]
    decreases n,
{
    if n == 0 {
        vstd::array::spec_array_fill_for_copy_type::<u32, 64>(0u32)
    } else {
        vstd::array::spec_array_update(array64(s, (n - 1) as nat), n - 1, s[n - 1])
    }
}

pub proof fn lemma_array64(s: Seq<u32>, n: nat)
    requires
        n <= 64,
        n <= s.len(),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] array64(s, n)@[i] == s[i],
    decreases n,
{
    if n > 0 {
        lemma_array64(s, (n - 1) as nat);
        let prev = array64(s, (n - 1) as nat);
        assert(array64(s, n) == vstd::array::spec_array_update(prev, n - 1, s[n - 1]));
        assert(array64(s, n)@ == prev@.update(n - 1, s[n - 1]));
    }
}

pub proof fn lemma_array64_view(s: Seq<u32>)
    requires
        s.len() == 64,
    ensures
        array64(s, 64)@ == s,
{
    lemma_array64(s, 64);
    assert(array64(s, 64)@ =~= s);
}

/// The double rounds keep the length of the state.
proof fn lemma_double_rounds_len(s: Seq<u32>, n: nat)
    requires
        s.len() == 16,
    ensures
        crate::guts::double_rounds(s, n).len() == 16,
    decreases n,
{
    if n > 0 {
        lemma_double_rounds_len(s, (n - 1) as nat);
    }
}

/// The word positions `bp * 16 + 16 * j + i` of the blocks `bp + j` that `refill4` generates.
proof fn lemma_pos_split(bp: u64, j: int, i: int)
    requires
        0 <= j < 4,
        0 <= i < 16,
    ensures
        ({
            let p = (bp as int * 16 + 16 * j + i) % word_pos_modulus();
            &&& p % 16 == i
            &&& (p / 16) as u64 == bp.wrapping_add(j as u64)
        }),
{
    let x = bp as int * 16 + 16 * j + i;
    if bp as int + j < 0x1_0000_0000_0000_0000 {
        assert(x % word_pos_modulus() == x);
        assert(x / 16 == bp as int + j);
    } else {
        assert(x % word_pos_modulus() == x - word_pos_modulus());
        assert((x - word_pos_modulus()) / 16 == bp as int + j - 0x1_0000_0000_0000_0000);
    }
}

/// `refill4` generates 64 words.
proof fn lemma_keystream4_len(st: ChaCha, dr: nat)
    requires
        st.b_words().len() == 4,
        st.c_words().len() == 4,
        st.d_words().len() == 4,
    ensures
        st.keystream4(dr).len() == 64,
{
    lemma_double_rounds_len(st.block_input(0), dr);
    lemma_double_rounds_len(st.block_input(1), dr);
    lemma_double_rounds_len(st.block_input(2), dr);
    lemma_double_rounds_len(st.block_input(3), dr);
}

/// The blocks that `refill4` generates are the keystream from the block position.
proof fn lemma_keystream4(st: ChaCha, dr: nat)
    requires
        st.b_words().len() == 4,
        st.c_words().len() == 4,
        st.d_words().len() == 4,
    ensures
        st.keystream4(dr).len() == 64,
        forall|k: int|
            0 <= k < 64 ==> #[trigger] st.keystream4(dr)[k] == keystream_word(
                st.key(),
                st.nonce(),
                dr,
                st.block_pos() as int * 16 + k,
            ),
{
    reveal(keystream_word);
    crate::simd::lemma_split_join(st.d_words()[2], st.d_words()[3]);
    lemma_double_rounds_len(st.block_input(0), dr);
    lemma_double_rounds_len(st.block_input(1), dr);
    lemma_double_rounds_len(st.block_input(2), dr);
    lemma_double_rounds_len(st.block_input(3), dr);
    assert forall|k: int| 0 <= k < 64 implies #[trigger] st.keystream4(dr)[k] == keystream_word(
        st.key(),
        st.nonce(),
        dr,
        st.block_pos() as int * 16 + k,
    ) by {
        let j = k / 16;
        let i = k % 16;
        lemma_pos_split(st.block_pos(), j, i);
        let block = st.block_pos().wrapping_add(j as u64);
        assert(st.block_input(j as u64) =~= crate::guts::chacha_constants() + st.key() + seq![
            crate::simd::lo(block),
            crate::simd::hi(block),
            crate::simd::lo(st.nonce()),
            crate::simd::hi(st.nonce()),
        ]);
        assert(st.block_pos() as int * 16 + k == st.block_pos() as int * 16 + 16 * j + i);
    }
}

/// Producing one word outputs the keystream word at the word position, and keeps the invariant
/// with the next position.
pub proof fn lemma_chacha_step(buf: Seq<u32>, st: ChaCha, dr: nat)
    requires
        buf_inv(buf, st, dr),
        st.b_words().len() == 4,
        st.c_words().len() == 4,
        st.d_words().len() == 4,
    ensures
        ({
            let s = chacha_step(buf, st, dr);
            &&& buf_inv(s.0, s.1, dr)
            &&& s.1.b_words() == st.b_words()
            &&& s.1.c_words() == st.c_words()
            &&& s.1.key() == st.key()
            &&& s.1.nonce() == st.nonce()
            &&& s.1.b_words().len() == 4
            &&& s.1.c_words().len() == 4
            &&& s.1.d_words().len() == 4
            &&& s.2 == keystream_word(st.key(), st.nonce(), dr, word_pos_of(buf, st))
            &&& word_pos_of(s.0, s.1) % word_pos_modulus() == (word_pos_of(buf, st) + 1)
                % word_pos_modulus()
        }),
{
    reveal(buf_inv);
    let s = chacha_step(buf, st, dr);
    let bp = st.block_pos();
    if buf[0] >= 64 {
        lemma_keystream4(st, dr);
        let st2 = st.advanced4();
        crate::simd::lemma_join_split(bp.wrapping_add(4));
        assert(st2.block_pos() == bp.wrapping_add(4));
        assert(st2.block_pos().wrapping_sub(4) == bp);
        assert(st2.key() =~= st.key());
        assert forall|i: int| s.0[0] <= i < 64 implies #[trigger] s.0[i] == keystream_word(
            s.1.key(),
            s.1.nonce(),
            dr,
            s.1.block_pos().wrapping_sub(4) as int * 16 + i,
        ) by {}
    } else {
        let idx = buf[0] as int;
        assert forall|i: int| s.0[0] <= i < 64 implies #[trigger] s.0[i] == keystream_word(
            s.1.key(),
            s.1.nonce(),
            dr,
            s.1.block_pos().wrapping_sub(4) as int * 16 + i,
        ) by {
            assert(buf[i] == keystream_word(st.key(), st.nonce(), dr, bp.wrapping_sub(4) as int * 16 + i));
        }
        if idx + 1 == 64 {
            if bp >= 4 {
                assert(bp.wrapping_sub(4) == bp - 4);
            } else {
                assert(bp.wrapping_sub(4) as int == bp as int - 4 + 0x1_0000_0000_0000_0000);
            }
        }
    }
}

/// `set_word_pos`: the block of word position `word_offset`, truncated to 64 bits, and the word
/// in it give the position modulo 2^68.
proof fn lemma_word_pos_block(word_offset: u128, block: u64)
    requires
        block == (word_offset / 16) as u64,
    ensures
        word_offset as int % word_pos_modulus() == block as int * 16 + word_offset as int % 16,
{
    let q: u128 = word_offset / 16;
    assert(block as u128 == q & 0xffff_ffff_ffff_ffffu128) by (bit_vector)
        requires
            block == q as u64,
    ;
    vstd::bits::lemma_u128_low_bits_mask_is_mod(q, 64);
    vstd::arithmetic::power2::lemma2_to64_rest();
    let w = word_offset as int;
    let n = w % 16;
    let a = q as int / 0x1_0000_0000_0000_0000;
    let b = q as int % 0x1_0000_0000_0000_0000;
    assert(block as int == b);
    assert(w == 16 * q + n);
    assert(q == 0x1_0000_0000_0000_0000 * a + b);
    assert(w == word_pos_modulus() * a + (16 * b + n));
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        w,
        word_pos_modulus(),
        a,
        16 * b + n,
    );
}

/// After `reset_and_skip(n)` with `n != 0`: the buffer holds the four blocks from block position
/// of `st`, and the core has moved past them.
proof fn lemma_reset_generate(buf: Seq<u32>, st: ChaCha, dr: nat, n: int)
    requires
        0 < n < 16,
        st.b_words().len() == 4,
        st.c_words().len() == 4,
        st.d_words().len() == 4,
        buf == st.keystream4(dr).update(0, n as u32),
    ensures
        buf_inv(buf, st.advanced4(), dr),
        word_pos_of(buf, st.advanced4()) == st.block_pos() as int * 16 + n,
        st.advanced4().b_words() == st.b_words(),
        st.advanced4().c_words() == st.c_words(),
        st.advanced4().nonce() == st.nonce(),
{
    reveal(buf_inv);
    lemma_keystream4(st, dr);
    let st2 = st.advanced4();
    crate::simd::lemma_join_split(st.block_pos().wrapping_add(4));
    assert(st2.block_pos().wrapping_sub(4) == st.block_pos());
    assert(st2.key() =~= st.key());
}

/// A new block RNG's buffer is empty.
proof fn lemma_empty_buffers(st: ChaCha, dr: nat)
    ensures
        forall|buf: Seq<u32>|
            buf.len() == 64 && buf[0] == 64 ==> #[trigger] buf_inv(buf, st, dr) && word_pos_of(
                buf,
                st,
            ) == st.block_pos() as int * 16,
{
    assert forall|buf: Seq<u32>| buf.len() == 64 && buf[0] == 64 implies #[trigger] buf_inv(
        buf,
        st,
        dr,
    ) && word_pos_of(buf, st) == st.block_pos() as int * 16 by {
        lemma_reset_empty(buf, st, dr);
    }
}

/// After `reset_and_skip(0)`: the buffer is empty.
proof fn lemma_reset_empty(buf: Seq<u32>, st: ChaCha, dr: nat)
    requires
        buf.len() == 64,
        buf[0] == 64,
    ensures
        buf_inv(buf, st, dr),
        word_pos_of(buf, st) == st.block_pos() as int * 16,
{
    reveal(buf_inv);
}

// ================================================ the developer's specification of positions
//
// The developer's specification (`verus_human_writtent_spec/src/chacha.rs`, collected in
// `crate::reference`) also tracks the cursor: the block counter and the buffer index, from which
// `get_word_pos` computes its result. The lemmas below relate it to the specification above.

// Equal ChaCha states are those with the same seed, counter and nonce (for the derived
// `PartialEq` of the cores, whose specification is in those terms).
broadcast use crate::equiv::lemma_same_iff;

/// `p % period()` (for the abstract-state module, which does not import `vstd`'s prelude).
pub open spec fn mod_period(p: int) -> int {
    p % crate::reference::period()
}

/// The cursor of a buffer and a ChaCha state: the block counter and the read index.
pub open spec fn chacha_cursor(buf: Seq<u32>, st: ChaCha) -> (u64, usize) {
    (st.spec_counter(), buf[0] as usize)
}

/// The cursor after producing one word.
pub open spec fn step_cursor(c: u64, i: usize) -> (u64, usize) {
    if i >= 64 {
        (crate::reference::counter_add(c, 4), 1usize)
    } else {
        (c, (i + 1) as usize)
    }
}

/// `advance_cursor` advances by single steps.
pub proof fn lemma_advance_cursor_step(c: u64, i: usize, n: int)
    requires
        1 <= i <= 64,
        n >= 0,
    ensures
        crate::reference::advance_cursor(c, i, 0) == (c, i),
        1 <= crate::reference::advance_cursor(c, i, n).1 <= 64,
        crate::reference::advance_cursor(c, i, n + 1) == step_cursor(
            crate::reference::advance_cursor(c, i, n).0,
            crate::reference::advance_cursor(c, i, n).1,
        ),
{
    let m = crate::reference::counter_modulus();
    if n + 1 <= 64 - i {
    } else if n == 64 - i {
        assert((1int + 63) / 64 == 1);
        assert((1int - 1) % 64 == 0);
    } else {
        let left = n - (64 - i);
        let t = left / 64;
        let u = left % 64;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(left, 64);
        assert(left == 64 * t + u);
        assert(0 <= u < 64);
        let k = (left + 63) / 64;
        let k1 = (left + 64) / 64;
        let c1 = crate::reference::counter_add(c, 4 * k);
        if u == 0 {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left + 63, 64, t, 63);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left + 64, 64, t + 1, 0);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left - 1, 64, t - 1, 63);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left, 64, t, 0);
            assert(k == t && k1 == t + 1);
            // counter_add(counter_add(c, 4t), 4) == counter_add(c, 4t + 4)
            vstd::arithmetic::div_mod::lemma_add_mod_noop(c as int + 4 * t, 4, m);
            vstd::arithmetic::div_mod::lemma_mod_twice(c as int + 4 * t, m);
            assert(crate::reference::counter_add(c1, 4) == crate::reference::counter_add(c, 4 * k1));
        } else {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left + 63, 64, t + 1, u - 1);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left + 64, 64, t + 1, u);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left - 1, 64, t, u - 1);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(left, 64, t, u);
            assert(k == t + 1 && k1 == t + 1);
        }
    }
}

/// The read index of a buffer that satisfies the invariant.
pub proof fn lemma_buf_index(buf: Seq<u32>, st: ChaCha, dr: nat)
    requires
        buf_inv(buf, st, dr),
    ensures
        buf.len() == 64,
        1 <= buf[0] <= 64,
{
    reveal(buf_inv);
}

/// The cursor after one word of output (`chacha_step`).
pub proof fn lemma_chacha_step_cursor(buf: Seq<u32>, st: ChaCha, dr: nat)
    requires
        buf_inv(buf, st, dr),
        st.b_words().len() == 4,
        st.c_words().len() == 4,
        st.d_words().len() == 4,
    ensures
        ({
            let s = chacha_step(buf, st, dr);
            let c = chacha_cursor(buf, st);
            &&& chacha_cursor(s.0, s.1) == step_cursor(c.0, c.1)
            &&& s.1.spec_seed() == st.spec_seed()
            &&& s.1.spec_nonce() == st.spec_nonce()
        }),
{
    lemma_buf_index(buf, st, dr);
    crate::equiv::lemma_spec_counter_nonce(st);
    if buf[0] >= 64 {
        lemma_keystream4_len(st, dr);
        let st2 = st.advanced4();
        crate::equiv::lemma_spec_counter_nonce(st2);
        crate::simd::lemma_join_split(st.block_pos().wrapping_add(4));
        crate::equiv::lemma_counter_add(st.block_pos(), 4);
    }
}

/// `set_word_pos`: the developer's cursor after seeking to `word_offset`.
pub proof fn lemma_seek_cursor(word_offset: u128, block: u64)
    requires
        block == (word_offset / 16) as u64,
    ensures
        crate::reference::seek_cursor(word_offset as int) == if word_offset % 16 == 0 {
            (block, 64usize)
        } else {
            (block.wrapping_add(4), (word_offset % 16) as usize)
        },
{
    lemma_word_pos_block(word_offset, block);
    let n = word_offset as int % 16;
    let q = word_offset as int % crate::reference::period();
    assert(q == block as int * 16 + n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(q, 16, block as int, n);
    crate::equiv::lemma_counter_add(block, 4);
}

/// A block-aligned position `c * 16` is less than 2^68.
pub proof fn lemma_aligned_pos(c: u64)
    ensures
        (c as int * 16) % crate::reference::period() == c as int * 16,
{
    vstd::arithmetic::div_mod::lemma_small_mod((c as int * 16) as nat, crate::reference::period() as nat);
}

/// Positions modulo 2^68.
pub proof fn lemma_pos_mod(x: int, n: int)
    ensures
        ((x % crate::reference::period()) + n) % crate::reference::period() == (x + n)
            % crate::reference::period(),
        (x % crate::reference::period()) % crate::reference::period() == x % crate::reference::period(),
        crate::reference::period() == word_pos_modulus(),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, n, crate::reference::period());
    vstd::arithmetic::div_mod::lemma_mod_twice(x, crate::reference::period());
    vstd::arithmetic::div_mod::lemma_mod_twice(n, crate::reference::period());
}

/// The position that `get_word_pos` computes is the developer's `raw_pos` of the cursor.
pub proof fn lemma_raw_pos(buf: Seq<u32>, st: ChaCha)
    requires
        1 <= buf[0] <= 64,
    ensures
        word_pos_of(buf, st) == crate::reference::raw_pos(
            chacha_cursor(buf, st).0,
            chacha_cursor(buf, st).1,
        ),
{
    crate::equiv::lemma_spec_counter_nonce(st);
}

} // verus!

macro_rules! chacha_impl {
    ($ChaChaXCore:ident, $ChaChaXRng:ident, $rounds:expr, $doc:expr, $abst:ident,) => {
        verus! {

        #[doc=$doc]
        #[derive(Clone, PartialEq, Eq)]
        pub struct $ChaChaXCore {
            state: ChaCha,
        }

        impl $ChaChaXCore {
            /// The ChaCha state.
            pub closed spec fn chacha(&self) -> ChaCha {
                self.state
            }

            /// The core after `generate`: the block position advanced by four blocks.
            pub closed spec fn advanced(&self) -> Self {
                $ChaChaXCore { state: self.state.advanced4() }
            }

            // The developer's specification (`verus_human_writtent_spec/src/chacha.rs`).

            /// The seed (developer's specification).
            pub closed spec fn spec_seed(&self) -> Seq<u8> {
                self.state.spec_seed()
            }

            /// The block counter (developer's specification).
            pub closed spec fn spec_counter(&self) -> u64 {
                self.state.spec_counter()
            }

            /// The stream ID (developer's specification).
            pub closed spec fn spec_stream(&self) -> u64 {
                self.state.spec_nonce()
            }

            /// The state of a new core with the given seed (developer's specification).
            pub open spec fn initialized(&self, seed: Seq<u8>) -> bool {
                &&& self.spec_seed() == seed
                &&& self.spec_counter() == 0
                &&& self.spec_stream() == 0
            }

            /// A clone of the core is equal to it. (`Clone` is derived: Verus states only that the
            /// fields, which are private, are clones.) After `let c = core.clone()`, callers have
            /// `cloned(core, c)`.
            pub proof fn lemma_clone(&self, c: &Self)
                requires
                    cloned(*self, *c),
                ensures
                    *c == *self,
            {
            }
        }

        impl Generator for $ChaChaXCore {
            type Output = [u32; 64];

            // generate four consecutive ChaCha blocks and advance the block counter
            // (and, by the specification of `Generator` in `trusted.rs`, `generate_next` and
            // `generate_output` below)
            #[inline]
            fn generate(&mut self, output: &mut Self::Output)
                ensures
                    // the developer's specification
                    final(self).spec_seed() == old(self).spec_seed(),
                    final(self).spec_stream() == old(self).spec_stream(),
                    final(self).spec_counter() == crate::reference::counter_add(old(self).spec_counter(), 4),
                    final(output)@ == crate::reference::wide(
                        old(self).spec_seed(), old(self).spec_stream(),
                        old(self).spec_counter(), $rounds as nat
                    ),
            {
                self.state.refill4($rounds, output);
                proof {
                    lemma_keystream4_len(old(self).state, $rounds as nat);
                    lemma_array64_view(old(self).state.keystream4($rounds as nat));
                    assert(*output =~= <$ChaChaXCore as crate::trusted::external_specs::GeneratorSpec>::generate_output(&*old(self)));
                }
            }
        }

        impl SeedableRng for $ChaChaXCore {
            type Seed = [u8; 32];

            #[inline]
            fn from_seed(seed: Self::Seed) -> (r: Self)
                ensures
                    r.chacha().b_words() == crate::simd::le_words(seed@.subrange(0, 16)),
                    r.chacha().c_words() == crate::simd::le_words(seed@.subrange(16, 32)),
                    r.chacha().d_words() == seq![0u32, 0u32, 0u32, 0u32],
                    // the developer's specification
                    r.initialized(seed@),
            {
                proof {
                    assert(((0u8 as u32) | ((0u8 as u32) << 8u32) | ((0u8 as u32) << 16u32) | ((0u8 as u32) << 24u32)) == 0u32) by (bit_vector);
                    assert((0u32 as u64) | ((0u32 as u64) << 32u32) == 0u64) by (bit_vector);
                }
                $ChaChaXCore {
                    state: ChaCha::new(&seed, &[0u8; 8]),
                }
            }
        }

        /// A cryptographically secure random number generator that uses the ChaCha algorithm.
        ///
        /// ChaCha is a stream cipher designed by Daniel J. Bernstein[^1], that we use as an RNG. It is
        /// an improved variant of the Salsa20 cipher family, which was selected as one of the "stream
        /// ciphers suitable for widespread adoption" by eSTREAM[^2].
        ///
        /// ChaCha uses add-rotate-xor (ARX) operations as its basis. These are safe against timing
        /// attacks, although that is mostly a concern for ciphers and not for RNGs. We provide a SIMD
        /// implementation to support high throughput on a variety of common hardware platforms.
        ///
        /// With the ChaCha algorithm it is possible to choose the number of rounds the core algorithm
        /// should run. The number of rounds is a tradeoff between performance and security, where 8
        /// rounds is the minimum potentially secure configuration, and 20 rounds is widely used as a
        /// conservative choice.
        ///
        /// We use a 64-bit counter and 64-bit stream identifier as in Bernstein's implementation[^1]
        /// except that we use a stream identifier in place of a nonce. A 64-bit counter over 64-byte
        /// (16 word) blocks allows 1 ZiB of output before cycling, and the stream identifier allows
        /// 2<sup>64</sup> unique streams of output per seed. Both counter and stream are initialized
        /// to zero but may be set via the `set_word_pos` and `set_stream` methods.
        ///
        /// The word layout is:
        ///
        /// ```text
        /// constant  constant  constant  constant
        /// seed      seed      seed      seed
        /// seed      seed      seed      seed
        /// counter   counter   stream_id stream_id
        /// ```
        ///
        /// This implementation uses an output buffer of sixteen `u32` words, and uses
        /// [`BlockRng`] to implement the [`TryRng`] methods.
        ///
        /// [^1]: D. J. Bernstein, [*ChaCha, a variant of Salsa20*](
        ///       https://cr.yp.to/chacha.html)
        ///
        /// [^2]: [eSTREAM: the ECRYPT Stream Cipher Project](
        ///       http://www.ecrypt.eu.org/stream/)
        #[derive(Clone, Debug)]
        pub struct $ChaChaXRng {
            rng: BlockRng<$ChaChaXCore>,
        }

        impl $ChaChaXRng {
            /// The ChaCha state of the core.
            pub closed spec fn chacha(&self) -> ChaCha {
                self.rng.core.state
            }

            /// The block buffer (whose first word is the read index).
            pub closed spec fn buffer(&self) -> Seq<u32> {
                self.rng.results@
            }

            /// The invariant: the buffer holds the keystream of the ChaCha state.
            pub closed spec fn wf(&self) -> bool {
                &&& BlockRng::<$ChaChaXCore>::wf_view(self.rng.view())
                &&& buf_inv(self.buffer(), self.chacha(), $rounds as nat)
                &&& self.chacha().b_words().len() == 4
                &&& self.chacha().c_words().len() == 4
                &&& self.chacha().d_words().len() == 4
            }

            /// The word position, as `get_word_pos` returns it.
            pub closed spec fn word_pos(&self) -> int {
                word_pos_of(self.buffer(), self.chacha())
            }

            /// The seed, as `get_seed` returns it.
            pub closed spec fn seed(&self) -> Seq<u8> {
                crate::simd::le_bytes(self.chacha().b_words()) + crate::simd::le_bytes(
                    self.chacha().c_words(),
                )
            }

            /// The stream, as `get_stream` returns it.
            pub closed spec fn stream(&self) -> u64 {
                self.chacha().nonce()
            }

            /// The `k`-th word that the generator will output: the keystream from the word position.
            pub closed spec fn output_word(&self, k: int) -> u32 {
                keystream_word(self.chacha().key(), self.stream(), $rounds as nat, self.word_pos() + k)
            }

            /// The next `m` words of output.
            pub closed spec fn output_words(&self, m: nat) -> Seq<u32> {
                Seq::new(m, |k: int| self.output_word(k))
            }

            /// `step_view` of the block RNG is `chacha_step`.
            proof fn lemma_step(v: (Seq<u32>, $ChaChaXCore))
                requires
                    buf_inv(v.0, v.1.state, $rounds as nat),
                    v.1.state.b_words().len() == 4,
                    v.1.state.c_words().len() == 4,
                    v.1.state.d_words().len() == 4,
                ensures
                    ({
                        let s = BlockRng::<$ChaChaXCore>::step_view(v);
                        let c = chacha_step(v.0, v.1.state, $rounds as nat);
                        &&& s.0.0 == c.0
                        &&& s.0.1.state == c.1
                        &&& s.1 == c.2
                    }),
            {
                lemma_keystream4(v.1.state, $rounds as nat);
                lemma_array64_view(v.1.state.keystream4($rounds as nat));
            }

            /// Producing `m` words outputs the keystream from the word position.
            proof fn lemma_steps(v: (Seq<u32>, $ChaChaXCore), m: nat)
                requires
                    buf_inv(v.0, v.1.state, $rounds as nat),
                    v.1.state.b_words().len() == 4,
                    v.1.state.c_words().len() == 4,
                    v.1.state.d_words().len() == 4,
                ensures
                    ({
                        let s = BlockRng::<$ChaChaXCore>::steps_view(v, m);
                        let st = v.1.state;
                        &&& buf_inv(s.0.0, s.0.1.state, $rounds as nat)
                        &&& s.0.1.state.b_words() == st.b_words()
                        &&& s.0.1.state.c_words() == st.c_words()
                        &&& s.0.1.state.key() == st.key()
                        &&& s.0.1.state.nonce() == st.nonce()
                        &&& s.0.1.state.b_words().len() == 4
                        &&& s.0.1.state.c_words().len() == 4
                        &&& s.0.1.state.d_words().len() == 4
                        &&& s.1.len() == m
                        &&& forall|k: int| 0 <= k < m ==> #[trigger] s.1[k] == keystream_word(
                            st.key(),
                            st.nonce(),
                            $rounds as nat,
                            word_pos_of(v.0, st) + k,
                        )
                        &&& word_pos_of(s.0.0, s.0.1.state) % word_pos_modulus() == (word_pos_of(v.0, st) + m)
                            % word_pos_modulus()
                    }),
                decreases m,
            {
                if m > 0 {
                    let st = v.1.state;
                    Self::lemma_steps(v, (m - 1) as nat);
                    let p = BlockRng::<$ChaChaXCore>::steps_view(v, (m - 1) as nat);
                    Self::lemma_step(p.0);
                    lemma_chacha_step(p.0.0, p.0.1.state, $rounds as nat);
                    lemma_keystream_word_mod(
                        st.key(),
                        st.nonce(),
                        $rounds as nat,
                        word_pos_of(p.0.0, p.0.1.state),
                        word_pos_of(v.0, st) + (m - 1),
                    );
                    let s = BlockRng::<$ChaChaXCore>::steps_view(v, m);
                    assert forall|k: int| 0 <= k < m implies #[trigger] s.1[k] == keystream_word(
                        st.key(),
                        st.nonce(),
                        $rounds as nat,
                        word_pos_of(v.0, st) + k,
                    ) by {
                        if k < m - 1 {
                            assert(s.1[k] == p.1[k]);
                        }
                    }
                }
            }

            // The developer's specification (`verus_human_writtent_spec/src/chacha.rs`). Its `wf`
            // is the invariant `wf` above (`lemma_dev_wf` shows that it implies the developer's
            // definition).

            /// The seed (developer's specification: "returns the underlying 32-byte seed").
            pub closed spec fn spec_seed(&self) -> Seq<u8> {
                self.chacha().spec_seed()
            }

            /// The stream ID (developer's specification).
            pub closed spec fn spec_stream(&self) -> u64 {
                self.chacha().spec_nonce()
            }

            /// The block counter and the buffer's read index (developer's specification).
            pub closed spec fn cursor(&self) -> (u64, usize) {
                chacha_cursor(self.buffer(), self.chacha())
            }

            /// The read index is valid, `1..=64` (developer's specification).
            pub closed spec fn index_ok(&self) -> bool {
                BlockRng::<$ChaChaXCore>::wf_view(self.rng.view())
            }

            /// A new generator with the given seed and an empty buffer (developer's specification).
            pub open spec fn initialized(&self, seed: Seq<u8>) -> bool {
                &&& self.wf()
                &&& self.spec_seed() == seed
                &&& self.spec_stream() == 0
                &&& self.cursor() == (0u64, 64usize)
            }

            /// The word position as `get_word_pos` returns it (developer's specification).
            pub open spec fn spec_word_pos(&self) -> int {
                crate::reference::raw_pos(self.cursor().0, self.cursor().1)
            }

            /// The word position modulo the period, 2^68 (developer's specification).
            pub open spec fn canonical_pos(&self) -> int {
                self.spec_word_pos() % crate::reference::period()
            }

            /// `after` is this generator after `n` words of output (developer's specification).
            pub open spec fn advance(&self, after: &Self, n: int) -> bool {
                &&& after.wf()
                &&& after.spec_seed() == self.spec_seed()
                &&& after.spec_stream() == self.spec_stream()
                &&& after.cursor() == crate::reference::advance_cursor(self.cursor().0, self.cursor().1, n)
                &&& after.canonical_pos() == (self.canonical_pos() + n) % crate::reference::period()
            }

            /// Same seed, stream and word position (developer's specification).
            pub open spec fn same_abstract(&self, other: &Self) -> bool {
                &&& self.spec_seed() == other.spec_seed()
                &&& self.spec_stream() == other.spec_stream()
                &&& self.spec_word_pos() == other.spec_word_pos()
            }

            /// The next 32-bit output (developer's specification).
            pub open spec fn next_word_spec(&self) -> u32 {
                crate::reference::word(
                    self.spec_seed(),
                    self.spec_stream(),
                    self.spec_word_pos(),
                    $rounds as nat
                )
            }

            /// The next 64-bit output: the next two words, little-endian (developer's specification).
            pub open spec fn next_u64_spec(&self) -> u64 {
                crate::reference::join64(
                    self.next_word_spec(),
                    crate::reference::word(
                        self.spec_seed(),
                        self.spec_stream(),
                        self.spec_word_pos() + 1,
                        $rounds as nat
                    )
                )
            }

            /// The next `n` bytes of output (developer's specification).
            pub open spec fn bytes_spec(&self, n: nat) -> Seq<u8> {
                crate::reference::output_bytes(
                    self.spec_seed(),
                    self.spec_stream(),
                    self.spec_word_pos(),
                    n,
                    $rounds as nat
                )
            }

            /// A clone of the generator is equal to it. (`Clone` is derived: Verus states only that
            /// the fields, which are private, are clones.) After `let c = rng.clone()`, callers have
            /// `cloned(rng, c)`.
            pub proof fn lemma_clone(&self, c: &Self)
                requires
                    cloned(*self, *c),
                ensures
                    *c == *self,
            {
                assert(c.rng.results =~= self.rng.results);
            }

            /// The invariant implies a valid read index. (The developer's specification states
            /// `get_word_pos`, `eq` and the conversion to the abstract state for generators with a
            /// valid read index, but `wf` is closed and no function ensures `index_ok`; callers
            /// use this lemma.)
            pub proof fn lemma_wf_index_ok(&self)
                requires
                    self.wf(),
                ensures
                    self.index_ok(),
            {
            }

            /// The developer's seed, stream and position are the ones above.
            proof fn lemma_dev(&self)
                requires
                    self.index_ok(),
                ensures
                    self.spec_seed() == self.seed(),
                    self.spec_stream() == self.stream(),
                    self.spec_word_pos() == self.word_pos(),
                    crate::equiv::seed_has_key(self.spec_seed(), self.chacha().key()),
            {
                crate::equiv::lemma_spec_seed(self.chacha());
                crate::equiv::lemma_spec_counter_nonce(self.chacha());
                crate::equiv::lemma_seed_has_key(self.chacha().key());
                lemma_raw_pos(self.buffer(), self.chacha());
            }

            /// The developer's outputs are the ones above.
            proof fn lemma_dev_output(&self, n: nat)
                requires
                    self.index_ok(),
                ensures
                    self.next_word_spec() == self.output_word(0),
                    self.next_u64_spec() == crate::simd::join(self.output_word(0), self.output_word(1)),
                    self.bytes_spec(n) == crate::simd::le_bytes(self.output_words(((n + 3) / 4) as nat))
                        .take(n as int),
            {
                self.lemma_dev();
                let key = self.chacha().key();
                let seed = self.spec_seed();
                let s = self.spec_stream();
                let p = self.spec_word_pos();
                crate::equiv::lemma_word(seed, key, s, p, $rounds as nat);
                crate::equiv::lemma_word(seed, key, s, p + 1, $rounds as nat);
                crate::equiv::lemma_join64(self.output_word(0), self.output_word(1));
                crate::equiv::lemma_output_bytes(seed, key, s, p, n, $rounds as nat);
                assert(self.output_words(((n + 3) / 4) as nat) =~= Seq::new(
                    ((n + 3) / 4) as nat,
                    |k: int| keystream_word(key, s, $rounds as nat, p + k),
                ));
            }

            /// The developer's invariant (`wf` in `verus_human_writtent_spec`): a valid read
            /// index, and the unread words of the buffer are the reference `wide` output of the four
            /// blocks before the counter.
            proof fn lemma_dev_wf(&self)
                requires
                    self.wf(),
                ensures
                    self.index_ok(),
                    forall|j: int| self.cursor().1 as int <= j < 64 ==> #[trigger] self.buffer()[j]
                        == crate::reference::wide(
                        self.spec_seed(),
                        self.spec_stream(),
                        crate::reference::counter_add(self.cursor().0, -4),
                        $rounds as nat,
                    )[j],
            {
                hide(ChaCha::keystream4);
                hide(crate::reference::wide);
                hide(keystream_word);
                reveal(buf_inv);
                let st = self.chacha();
                let prev = ChaCha {
                    b: st.b,
                    c: st.c,
                    d: crate::simd::vec128_storage {
                        d: [
                            crate::simd::lo(st.block_pos().wrapping_sub(4)),
                            crate::simd::hi(st.block_pos().wrapping_sub(4)),
                            st.d.d[2],
                            st.d.d[3],
                        ],
                    },
                };
                crate::equiv::lemma_spec_counter_nonce(st);
                crate::equiv::lemma_spec_counter_nonce(prev);
                crate::simd::lemma_join_split(st.block_pos().wrapping_sub(4));
                crate::simd::lemma_split_join(st.d.d[2], st.d.d[3]);
                assert(prev.key() =~= st.key());
                assert(prev.spec_seed() =~= st.spec_seed());
                assert(prev.spec_counter() == crate::reference::counter_add(self.cursor().0, -4));
                crate::equiv::lemma_wide(prev, $rounds as nat);
                lemma_keystream4(prev, $rounds as nat);
                let w = crate::reference::wide(
                    self.spec_seed(),
                    self.spec_stream(),
                    crate::reference::counter_add(self.cursor().0, -4),
                    $rounds as nat,
                );
                assert(w == prev.keystream4($rounds as nat));
                assert forall|j: int| self.cursor().1 as int <= j < 64 implies #[trigger] self.buffer()[j]
                    == w[j] by {
                    assert(self.buffer()[j] == keystream_word(
                        st.key(),
                        st.nonce(),
                        $rounds as nat,
                        st.block_pos().wrapping_sub(4) as int * 16 + j,
                    ));
                    assert(prev.keystream4($rounds as nat)[j] == keystream_word(
                        prev.key(),
                        prev.nonce(),
                        $rounds as nat,
                        prev.block_pos() as int * 16 + j,
                    ));
                }
            }

            /// The developer's view of `m` words of output from a state with the invariant: the
            /// cursor advances by `m` steps, and the position by `m`.
            proof fn lemma_output_dev(&self, m: nat)
                requires
                    self.wf(),
                ensures
                    ({
                        let s = BlockRng::<$ChaChaXCore>::steps_view(self.rng.view(), m);
                        &&& chacha_cursor(s.0.0, s.0.1.state) == crate::reference::advance_cursor(
                            self.cursor().0,
                            self.cursor().1,
                            m as int,
                        )
                        &&& crate::reference::raw_pos(
                            chacha_cursor(s.0.0, s.0.1.state).0,
                            chacha_cursor(s.0.0, s.0.1.state).1,
                        ) % crate::reference::period() == (self.canonical_pos() + m)
                            % crate::reference::period()
                        &&& s.0.1.state.spec_seed() == self.spec_seed()
                        &&& s.0.1.state.spec_nonce() == self.spec_stream()
                    }),
            {
                let v = self.rng.view();
                let s = BlockRng::<$ChaChaXCore>::steps_view(v, m);
                Self::lemma_steps(v, m);
                Self::lemma_steps_cursor(v, m);
                lemma_buf_index(s.0.0, s.0.1.state, $rounds as nat);
                lemma_raw_pos(s.0.0, s.0.1.state);
                self.lemma_dev();
                lemma_pos_mod(self.word_pos(), m as int);
                crate::equiv::lemma_spec_seed(s.0.1.state);
                crate::equiv::lemma_spec_seed(self.chacha());
                crate::equiv::lemma_spec_counter_nonce(s.0.1.state);
                crate::equiv::lemma_spec_counter_nonce(self.chacha());
            }

            /// One word of output (`next_word`), from a state with the invariant: both
            /// specifications of the word and of the state after it.
            proof fn lemma_next_word(&self)
                requires
                    self.wf(),
                ensures
                    ({
                        let s = BlockRng::<$ChaChaXCore>::step_view(self.rng.view());
                        &&& s.1 == self.output_word(0)
                        &&& s.1 == self.next_word_spec()
                        &&& BlockRng::<$ChaChaXCore>::wf_view(s.0)
                        &&& buf_inv(s.0.0, s.0.1.state, $rounds as nat)
                        &&& s.0.1.state.b_words() == self.chacha().b_words()
                        &&& s.0.1.state.c_words() == self.chacha().c_words()
                        &&& s.0.1.state.nonce() == self.chacha().nonce()
                        &&& word_pos_of(s.0.0, s.0.1.state) % word_pos_modulus() == (self.word_pos() + 1)
                            % word_pos_modulus()
                        &&& chacha_cursor(s.0.0, s.0.1.state) == crate::reference::advance_cursor(
                            self.cursor().0,
                            self.cursor().1,
                            1,
                        )
                        &&& crate::reference::raw_pos(
                            chacha_cursor(s.0.0, s.0.1.state).0,
                            chacha_cursor(s.0.0, s.0.1.state).1,
                        ) % crate::reference::period() == (self.canonical_pos() + 1)
                            % crate::reference::period()
                        &&& s.0.1.state.spec_seed() == self.spec_seed()
                        &&& s.0.1.state.spec_nonce() == self.spec_stream()
                    }),
            {
                let v = self.rng.view();
                BlockRng::<$ChaChaXCore>::lemma_steps_1(v);
                BlockRng::<$ChaChaXCore>::lemma_step_wf(v);
                self.lemma_output(1);
                assert(self.output_words(1)[0] == self.output_word(0));
                self.lemma_output_dev(1);
                self.lemma_dev_output(0);
            }

            /// The developer's cursor after `m` words of output.
            proof fn lemma_steps_cursor(v: (Seq<u32>, $ChaChaXCore), m: nat)
                requires
                    buf_inv(v.0, v.1.state, $rounds as nat),
                    v.1.state.b_words().len() == 4,
                    v.1.state.c_words().len() == 4,
                    v.1.state.d_words().len() == 4,
                ensures
                    ({
                        let s = BlockRng::<$ChaChaXCore>::steps_view(v, m);
                        let c = chacha_cursor(v.0, v.1.state);
                        chacha_cursor(s.0.0, s.0.1.state) == crate::reference::advance_cursor(c.0, c.1, m as int)
                    }),
                decreases m,
            {
                let c = chacha_cursor(v.0, v.1.state);
                lemma_buf_index(v.0, v.1.state, $rounds as nat);
                lemma_advance_cursor_step(c.0, c.1, 0);
                if m > 0 {
                    Self::lemma_steps_cursor(v, (m - 1) as nat);
                    Self::lemma_steps(v, (m - 1) as nat);
                    let p = BlockRng::<$ChaChaXCore>::steps_view(v, (m - 1) as nat);
                    Self::lemma_step(p.0);
                    lemma_chacha_step_cursor(p.0.0, p.0.1.state, $rounds as nat);
                    lemma_advance_cursor_step(c.0, c.1, m - 1);
                }
            }

            /// `steps_view` of the generator's state, with the words it outputs.
            proof fn lemma_output(&self, m: nat)
                requires
                    self.wf(),
                ensures
                    ({
                        let s = BlockRng::<$ChaChaXCore>::steps_view(self.rng.view(), m);
                        &&& buf_inv(s.0.0, s.0.1.state, $rounds as nat)
                        &&& s.0.1.state.b_words() == self.chacha().b_words()
                        &&& s.0.1.state.c_words() == self.chacha().c_words()
                        &&& s.0.1.state.key() == self.chacha().key()
                        &&& s.0.1.state.nonce() == self.chacha().nonce()
                        &&& s.0.1.state.b_words().len() == 4
                        &&& s.0.1.state.c_words().len() == 4
                        &&& s.0.1.state.d_words().len() == 4
                        &&& s.1 == self.output_words(m)
                        &&& word_pos_of(s.0.0, s.0.1.state) % word_pos_modulus() == (self.word_pos() + m)
                            % word_pos_modulus()
                    }),
            {
                Self::lemma_steps(self.rng.view(), m);
                let s = BlockRng::<$ChaChaXCore>::steps_view(self.rng.view(), m);
                assert(s.1 =~= self.output_words(m));
            }
        }

        impl SeedableRng for $ChaChaXRng {
            type Seed = [u8; 32];

            #[inline]
            fn from_seed(seed: Self::Seed) -> (r: Self)
                ensures
                    r.wf(),
                    r.seed() == seed@,
                    r.stream() == 0,
                    r.word_pos() == 0,
                    // the developer's specification
                    r.initialized(seed@),
            {
                let core = $ChaChaXCore::from_seed(seed);
                proof {
                    assert(((0u32 as u64) | ((0u32 as u64) << 32u64)) == 0u64) by (bit_vector);
                    crate::simd::lemma_le_bytes_words(seed@.subrange(0, 16));
                    crate::simd::lemma_le_bytes_words(seed@.subrange(16, 32));
                    assert(seed@ =~= seed@.subrange(0, 16) + seed@.subrange(16, 32));
                }
                proof {
                    lemma_empty_buffers(core.chacha(), $rounds as nat);
                }
                Self {
                    rng: BlockRng::new(core),
                }
            }
        }

        // Each method is specified twice. The developer's specification: the functional guarantees
        // are conditional on the invariant `wf` (a trait implementation cannot add preconditions).
        // Claude's: the same, in terms of the specification functions above. The trusted
        // specification of `TryRng` (`trusted.rs`) adds one assumption, a valid buffer index for
        // `try_fill_bytes`.
        impl TryRng for $ChaChaXRng {
            type Error = Infallible;

            // return the next 32-bit word and advance the RNG by one word
            #[inline]
            fn try_next_u32(&mut self) -> (r: Result<u32, Infallible>)
                ensures
                    // the developer's specification
                    r.is_ok(),
                    old(self).wf() ==> old(self).advance(final(self), 1),
                    old(self).wf() ==> r == Ok::<u32, Infallible>(old(self).next_word_spec()),
                    // Claude's specification
                    final(self).index_ok(),
                    old(self).wf() ==> {
                        &&& r == Ok::<u32, Infallible>(old(self).output_word(0))
                        &&& final(self).wf()
                        &&& final(self).word_pos() % word_pos_modulus() == (old(self).word_pos() + 1)
                            % word_pos_modulus()
                        &&& final(self).seed() == old(self).seed()
                        &&& final(self).stream() == old(self).stream()
                    },
            {
                proof {
                    if self.wf() {
                        self.lemma_next_word();
                    }
                }
                Ok(self.rng.next_word())
            }

            // return the next 64-bit value and advance the RNG by two words
            #[inline]
            fn try_next_u64(&mut self) -> (r: Result<u64, Infallible>)
                ensures
                    // the developer's specification
                    r.is_ok(),
                    old(self).wf() ==> old(self).advance(final(self), 2),
                    old(self).wf() ==> r == Ok::<u64, Infallible>(old(self).next_u64_spec()),
                    // Claude's specification
                    final(self).index_ok(),
                    old(self).wf() ==> {
                        &&& r == Ok::<u64, Infallible>(
                            crate::simd::join(old(self).output_word(0), old(self).output_word(1)),
                        )
                        &&& final(self).wf()
                        &&& final(self).word_pos() % word_pos_modulus() == (old(self).word_pos() + 2)
                            % word_pos_modulus()
                        &&& final(self).seed() == old(self).seed()
                        &&& final(self).stream() == old(self).stream()
                    },
            {
                proof {
                    if self.wf() {
                        self.lemma_output(2);
                        assert(self.output_words(2)[0] == self.output_word(0));
                        assert(self.output_words(2)[1] == self.output_word(1));
                        self.lemma_output_dev(2);
                        self.lemma_dev_output(0);
                    }
                }
                Ok(self.rng.next_u64_from_u32())
            }

            // fill the destination with random bytes and advance the RNG accordingly
            // (requires `index_ok`, by the trusted specification of `TryRng`)
            #[inline]
            fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> (r: Result<(), Infallible>)
                ensures
                    // the developer's specification
                    r == Ok::<(), Infallible>(()),
                    old(self).wf() ==> old(self).advance(
                        final(self), crate::reference::words_for_bytes(old(bytes)@.len() as int)
                    ),
                    old(self).wf() ==> final(bytes)@ == old(self).bytes_spec(old(bytes)@.len()),
                    // Claude's specification
                    final(self).index_ok(),
                    old(self).wf() ==> {
                        &&& final(bytes)@ == crate::simd::le_bytes(
                            old(self).output_words(((old(bytes)@.len() + 3) / 4) as nat),
                        ).take(old(bytes)@.len() as int)
                        &&& final(self).wf()
                        &&& final(self).word_pos() % word_pos_modulus() == (old(self).word_pos() + (
                        old(bytes)@.len() + 3) / 4) % word_pos_modulus()
                        &&& final(self).seed() == old(self).seed()
                        &&& final(self).stream() == old(self).stream()
                    },
            {
                proof {
                    if self.wf() {
                        self.lemma_output(((bytes@.len() + 3) / 4) as nat);
                        self.lemma_output_dev(((bytes@.len() + 3) / 4) as nat);
                        self.lemma_dev_output(bytes@.len());
                    }
                }
                Ok(self.rng.fill_bytes(bytes))
            }
        }

        impl $ChaChaXRng {
            // The buffer is a 4-block window, i.e. it is always at a block-aligned position in the
            // stream but if the stream has been sought it may not be self-aligned.

            /// Get the offset from the start of the stream, in 32-bit words.
            ///
            /// Since the generated blocks are 16 words (2<sup>4</sup>) long and the
            /// counter is 64-bits, the offset is a 68-bit number. Sub-word offsets are
            /// not supported, hence the result can simply be multiplied by 4 to get a
            /// byte-offset.
            #[inline]
            pub fn get_word_pos(&self) -> (r: u128)
                ensures
                    r == self.word_pos(),
                    // the developer's specification (which requires `index_ok`)
                    self.index_ok() ==> r as int == self.spec_word_pos(),
            {
                proof {
                    if self.index_ok() {
                        lemma_raw_pos(self.buffer(), self.chacha());
                    }
                }
                let mut block_counter = self.rng.core.state.get_block_pos();
                if self.rng.word_offset() != 0 {
                    block_counter = block_counter.wrapping_sub(BUF_BLOCKS as u64);
                }
                let word_pos = u128::from(block_counter) * u128::from(BLOCK_WORDS);
                word_pos + self.rng.word_offset() as u128
            }

            /// Set the offset from the start of the stream, in 32-bit words.
            ///
            /// As with `get_word_pos`, we use a 68-bit number. Since the generator
            /// simply cycles at the end of its period (1 ZiB), we ignore the upper
            /// 60 bits.
            #[inline]
            pub fn set_word_pos(&mut self, word_offset: u128)
                ensures
                    final(self).wf(),
                    final(self).word_pos() == reduce_word_pos(word_offset),
                    final(self).seed() == old(self).seed(),
                    final(self).stream() == old(self).stream(),
                    // the developer's specification (which requires `index_ok`; not needed)
                    final(self).spec_seed() == old(self).spec_seed(),
                    final(self).spec_stream() == old(self).spec_stream(),
                    final(self).cursor() == crate::reference::seek_cursor(word_offset as int),
                    final(self).spec_word_pos() == (word_offset as int) % crate::reference::period(),
            {
                let block = (word_offset / u128::from(BLOCK_WORDS)) as u64;
                proof {
                    lemma_word_pos_block(word_offset, block);
                }
                self.rng.core.state.set_block_pos(block);
                let ghost st1 = self.chacha();
                proof {
                    crate::simd::lemma_join_split(block);
                    assert(st1.block_pos() == block);
                }
                self.rng
                    .reset_and_skip((word_offset % u128::from(BLOCK_WORDS)) as usize);
                proof {
                    let n = word_offset as int % 16;
                    if n != 0 {
                        lemma_keystream4_len(st1, $rounds as nat);
                        lemma_array64_view(st1.keystream4($rounds as nat));
                        lemma_reset_generate(self.buffer(), st1, $rounds as nat, n);
                    } else {
                        lemma_reset_empty(self.buffer(), st1, $rounds as nat);
                    }
                    // the developer's specification
                    lemma_seek_cursor(word_offset, block);
                    crate::equiv::lemma_spec_counter_nonce(st1);
                    crate::equiv::lemma_spec_counter_nonce(self.chacha());
                    crate::simd::lemma_join_split(block.wrapping_add(4));
                    lemma_buf_index(self.buffer(), self.chacha(), $rounds as nat);
                    lemma_raw_pos(self.buffer(), self.chacha());
                    assert(crate::reference::period() == word_pos_modulus());
                    assert(self.chacha().spec_seed() =~= old(self).chacha().spec_seed());
                }
            }

            /// Set the stream number.
            ///
            /// This is initialized to zero; 2<sup>64</sup> unique streams of output
            /// are available per seed/key.
            ///
            /// Note that in order to reproduce ChaCha output with a specific 64-bit
            /// nonce, one can convert that nonce to a `u64` in little-endian fashion
            /// and pass to this function. In theory a 96-bit nonce can be used by
            /// passing the last 64-bits to this function and using the first 32-bits as
            /// the most significant half of the 64-bit counter (which may be set
            /// indirectly via `set_word_pos`), but this is not directly supported.
            #[inline]
            pub fn set_stream(&mut self, stream: u64)
                requires
                    old(self).wf(),
                ensures
                    final(self).wf(),
                    final(self).stream() == stream,
                    final(self).word_pos() % word_pos_modulus() == old(self).word_pos()
                        % word_pos_modulus(),
                    final(self).seed() == old(self).seed(),
                    // the developer's specification
                    final(self).spec_seed() == old(self).spec_seed(),
                    final(self).spec_stream() == stream,
                    final(self).cursor() == crate::reference::stream_cursor(old(self).cursor().0, old(self).cursor().1),
                    final(self).canonical_pos() == old(self).canonical_pos(),
                    final(self).spec_word_pos() == old(self).canonical_pos(),
            {
                self.rng.core.state.set_nonce(stream);
                proof {
                    crate::simd::lemma_join_split(stream);
                    assert(BlockRng::<$ChaChaXCore>::view_index(self.rng.view()) >= 64 ==> self.wf()) by {
                        reveal(buf_inv);
                    }
                    // the developer's specification
                    lemma_buf_index(old(self).buffer(), old(self).chacha(), $rounds as nat);
                    lemma_raw_pos(old(self).buffer(), old(self).chacha());
                    crate::equiv::lemma_spec_counter_nonce(old(self).chacha());
                    crate::equiv::lemma_spec_counter_nonce(self.chacha());
                    crate::equiv::lemma_join64(crate::simd::lo(stream), crate::simd::hi(stream));
                    lemma_aligned_pos(old(self).chacha().spec_counter());
                    lemma_pos_mod(old(self).spec_word_pos(), 0);
                    assert(self.chacha().spec_seed() =~= old(self).chacha().spec_seed());
                }
                if self.rng.word_offset() != 0 {
                    let wp = self.get_word_pos();
                    self.set_word_pos(wp);
                }
            }

            /// Get the stream number.
            #[inline]
            pub fn get_stream(&self) -> (r: u64)
                ensures
                    r == self.stream(),
                    // the developer's specification
                    r == self.spec_stream(),
            {
                self.rng.core.state.get_nonce()
            }

            /// Get the seed.
            #[inline]
            pub fn get_seed(&self) -> (r: [u8; 32])
                ensures
                    r@ == self.seed(),
                    // the developer's specification
                    r@ == self.spec_seed(),
            {
                self.rng.core.state.get_seed()
            }
        }

        impl TryCryptoRng for $ChaChaXRng {}

        impl From<$ChaChaXCore> for $ChaChaXRng {
            fn from(core: $ChaChaXCore) -> (r: Self)
                ensures
                    r.wf(),
                    r.chacha() == core.chacha(),
                    // the developer's specification
                    r.spec_seed() == core.spec_seed(),
                    r.spec_stream() == core.spec_stream(),
                    r.cursor() == (core.spec_counter(), 64usize),
            {
                proof {
                    lemma_empty_buffers(core.chacha(), $rounds as nat);
                }
                $ChaChaXRng {
                    rng: BlockRng::new(core),
                }
            }
        }

        impl PartialEq<$ChaChaXRng> for $ChaChaXRng {
            // compare two RNGs by their seed, stream ID, and word position (as `get_word_pos`
            // returns it): `eq_spec` in `specs` below, which Verus checks this implementation
            // against. `a == b` is the derived `PartialEq` of the abstract state, also verified.
            fn eq(&self, rhs: &$ChaChaXRng) -> (r: bool)
                ensures
                    // Claude's specification
                    r == (self.seed() == rhs.seed() && self.stream() == rhs.stream()
                        && self.word_pos() == rhs.word_pos()),
                    // the developer's specification
                    self.index_ok() && rhs.index_ok() ==> r == self.same_abstract(rhs),
            {
                proof {
                    if self.index_ok() && rhs.index_ok() {
                        self.lemma_dev();
                        rhs.lemma_dev();
                    }
                }
                let a: $abst::$ChaChaXRng = self.into();
                let b: $abst::$ChaChaXRng = rhs.into();
                a == b
            }
        }
        impl Eq for $ChaChaXRng {}

        pub(crate) mod $abst {
            #[cfg(feature = "serde")]
            use serde::{Deserialize, Serialize};

            // The abstract state of a ChaCha stream, independent of implementation choices. The
            // comparison and serialization of this object is considered a semver-covered part of
            // the API.
            #[derive(Debug, PartialEq, Eq)]
            #[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
            // The derived `PartialEq` and `Eq` are verified (against `eq_spec` in `specs` below);
            // the derived `Debug` and `serde` implementations are not (see `trusted.rs`).
            #[verifier::external_derive(Debug)]
            #[verifier::external_derive(Serialize)]
            #[verifier::external_derive(Deserialize)]
            pub(crate) struct $ChaChaXRng {
                seed: [u8; 32],
                stream: u64,
                word_pos: u128,
            }

            impl $ChaChaXRng {
                pub closed spec fn seed_spec(&self) -> vstd::prelude::Seq<u8> {
                    vstd::prelude::View::view(&self.seed)
                }

                pub closed spec fn stream_spec(&self) -> u64 {
                    self.stream
                }

                pub closed spec fn word_pos_spec(&self) -> u128 {
                    self.word_pos
                }

                // The developer's specification.

                pub closed spec fn spec_seed(&self) -> vstd::prelude::Seq<u8> {
                    vstd::prelude::View::view(&self.seed)
                }

                pub closed spec fn spec_stream(&self) -> u64 {
                    self.stream
                }

                pub closed spec fn pos(&self) -> vstd::prelude::int {
                    self.word_pos as vstd::prelude::int
                }
            }

            impl From<&super::$ChaChaXRng> for $ChaChaXRng {
                // Forget all information about the input except what is necessary to determine the
                // outputs of any sequence of pub API calls.
                fn from(r: &super::$ChaChaXRng) -> (a: Self)
                    ensures
                        a.seed_spec() == r.seed(),
                        a.stream_spec() == r.stream(),
                        a.word_pos_spec() == r.word_pos(),
                        // the developer's specification
                        a.spec_seed() == r.spec_seed(),
                        a.spec_stream() == r.spec_stream(),
                        r.index_ok() ==> a.pos() == r.spec_word_pos(),
                {
                    Self {
                        seed: r.get_seed(),
                        stream: r.get_stream(),
                        word_pos: r.get_word_pos(),
                    }
                }
            }

            impl From<&$ChaChaXRng> for super::$ChaChaXRng {
                // Construct one of the possible concrete RNGs realizing an abstract state.
                fn from(a: &$ChaChaXRng) -> (r: Self)
                    ensures
                        r.wf(),
                        r.seed() == a.seed_spec(),
                        r.stream() == a.stream_spec(),
                        r.word_pos() == super::reduce_word_pos(a.word_pos_spec()),
                        // the developer's specification
                        r.spec_seed() == a.spec_seed(),
                        r.spec_stream() == a.spec_stream(),
                        r.spec_word_pos() == super::mod_period(a.pos()),
                {
                    use rand_core::SeedableRng;
                    let mut r = Self::from_seed(a.seed);
                    r.set_stream(a.stream);
                    r.set_word_pos(a.word_pos);
                    r
                }
            }

            // Specifications that `vstd` and `trusted.rs` attach to traits, for this generator.
            // They contain only specification functions, which do not exist in a normal build;
            // hence the `cfg`, which leaves the compiled program unchanged.
            #[cfg(verus_keep_ghost)]
            mod specs {
                use super::super::*;

                // `Generator::generate` (see `trusted.rs`) for the core: one call of `refill4`.
                impl crate::trusted::external_specs::GeneratorSpecImpl for $ChaChaXCore {
                    open spec fn generate_next(&self) -> &Self {
                        &self.advanced()
                    }

                    open spec fn generate_output(&self) -> [u32; 64] {
                        array64(self.chacha().keystream4($rounds as nat), 64)
                    }
                }

                // The invariant that `TryRng::try_fill_bytes` may assume (see `trusted.rs`): the
                // read index of the buffer is valid. (Not the functional invariant `wf`: each
                // method's guarantees are conditional on it.)
                impl crate::trusted::external_specs::TryRngSpecImpl for $ChaChaXRng {
                    open spec fn try_rng_inv(&self) -> bool {
                        self.index_ok()
                    }
                }

                // `==` on the cores (derived): the same seed, counter and stream, i.e. the same
                // ChaCha state (`crate::equiv::lemma_same_iff`).
                impl vstd::std_specs::cmp::PartialEqSpecImpl for $ChaChaXCore {
                    open spec fn obeys_eq_spec() -> bool {
                        true
                    }

                    open spec fn eq_spec(&self, other: &$ChaChaXCore) -> bool {
                        &&& self.spec_seed() == other.spec_seed()
                        &&& self.spec_counter() == other.spec_counter()
                        &&& self.spec_stream() == other.spec_stream()
                    }
                }

                // `==` on the generators (`PartialEq::eq` above) compares the abstract states.
                impl vstd::std_specs::cmp::PartialEqSpecImpl for $ChaChaXRng {
                    open spec fn obeys_eq_spec() -> bool {
                        true
                    }

                    open spec fn eq_spec(&self, other: &$ChaChaXRng) -> bool {
                        &&& self.seed() == other.seed()
                        &&& self.stream() == other.stream()
                        &&& self.word_pos() == other.word_pos()
                    }
                }

                // The derived `==` on the abstract states compares the fields.
                impl vstd::std_specs::cmp::PartialEqSpecImpl for super::$ChaChaXRng {
                    open spec fn obeys_eq_spec() -> bool {
                        true
                    }

                    open spec fn eq_spec(&self, other: &super::$ChaChaXRng) -> bool {
                        &&& self.seed_spec() =~= other.seed_spec()
                        &&& self.stream_spec() == other.stream_spec()
                        &&& self.word_pos_spec() == other.word_pos_spec()
                    }
                }

                // The conversions (`From`) below are specified by their own `ensures`, not by
                // `vstd`'s generic specifications.
                impl vstd::std_specs::convert::FromSpecImpl<$ChaChaXCore> for $ChaChaXRng {
                    open spec fn obeys_from_spec() -> bool {
                        false
                    }

                    open spec fn from_spec(v: $ChaChaXCore) -> Self {
                        arbitrary()
                    }
                }

                impl vstd::std_specs::convert::FromSpecImpl<&$ChaChaXRng> for super::$ChaChaXRng {
                    open spec fn obeys_from_spec() -> bool {
                        false
                    }

                    open spec fn from_spec(v: &$ChaChaXRng) -> Self {
                        arbitrary()
                    }
                }

                impl vstd::std_specs::convert::FromSpecImpl<&super::$ChaChaXRng> for $ChaChaXRng {
                    open spec fn obeys_from_spec() -> bool {
                        false
                    }

                    open spec fn from_spec(v: &super::$ChaChaXRng) -> Self {
                        arbitrary()
                    }
                }
            }
        }

        } // verus!
    };
}

chacha_impl!(
    ChaCha20Core,
    ChaCha20Rng,
    10,
    "ChaCha with 20 rounds",
    abstract20,
);
chacha_impl!(
    ChaCha12Core,
    ChaCha12Rng,
    6,
    "ChaCha with 12 rounds",
    abstract12,
);
chacha_impl!(
    ChaCha8Core,
    ChaCha8Rng,
    4,
    "ChaCha with 8 rounds",
    abstract8,
);

#[cfg(test)]
mod test {
    #[cfg(feature = "serde")]
    use super::{ChaCha8Rng, ChaCha12Rng, ChaCha20Rng};
    use rand_core::{Rng, SeedableRng};

    type ChaChaRng = super::ChaCha20Rng;

    #[cfg(feature = "serde")]
    #[test]
    fn test_chacha_serde_roundtrip() {
        let seed = [
            1, 0, 52, 0, 0, 0, 0, 0, 1, 0, 10, 0, 22, 32, 0, 0, 2, 0, 55, 49, 0, 11, 0, 0, 3, 0, 0,
            0, 0, 0, 2, 92,
        ];
        let mut rng1 = ChaCha20Rng::from_seed(seed);
        let mut rng2 = ChaCha12Rng::from_seed(seed);
        let mut rng3 = ChaCha8Rng::from_seed(seed);

        let encoded1 = serde_json::to_string(&rng1).unwrap();
        let encoded2 = serde_json::to_string(&rng2).unwrap();
        let encoded3 = serde_json::to_string(&rng3).unwrap();

        let mut decoded1: ChaCha20Rng = serde_json::from_str(&encoded1).unwrap();
        let mut decoded2: ChaCha12Rng = serde_json::from_str(&encoded2).unwrap();
        let mut decoded3: ChaCha8Rng = serde_json::from_str(&encoded3).unwrap();

        assert_eq!(rng1, decoded1);
        assert_eq!(rng2, decoded2);
        assert_eq!(rng3, decoded3);

        assert_eq!(rng1.next_u32(), decoded1.next_u32());
        assert_eq!(rng2.next_u32(), decoded2.next_u32());
        assert_eq!(rng3.next_u32(), decoded3.next_u32());
    }

    // This test validates that:
    // 1. a hard-coded serialization demonstrating the format at time of initial release can still
    //    be deserialized to a ChaChaRng
    // 2. re-serializing the resultant object produces exactly the original string
    //
    // Condition 2 is stronger than necessary: an equivalent serialization (e.g. with field order
    // permuted, or whitespace differences) would also be admissible, but would fail this test.
    // However testing for equivalence of serialized data is difficult, and there shouldn't be any
    // reason we need to violate the stronger-than-needed condition, e.g. by changing the field
    // definition order.
    #[cfg(feature = "serde")]
    #[test]
    fn test_chacha_serde_format_stability() {
        let j = r#"{"seed":[4,8,15,16,23,42,4,8,15,16,23,42,4,8,15,16,23,42,4,8,15,16,23,42,4,8,15,16,23,42,4,8],"stream":27182818284,"word_pos":314159265359}"#;
        let r: ChaChaRng = serde_json::from_str(j).unwrap();
        let j1 = serde_json::to_string(&r).unwrap();
        assert_eq!(j, j1);
    }

    #[test]
    fn test_chacha_construction() {
        let seed = [
            0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0,
            0, 0, 0,
        ];
        let mut rng1 = ChaChaRng::from_seed(seed);
        assert_eq!(rng1.next_u32(), 137206642);

        let mut rng2 = ChaChaRng::from_rng(&mut rng1);
        assert_eq!(rng2.next_u32(), 1325750369);
    }

    #[test]
    fn test_chacha_true_values_a() {
        // Test vectors 1 and 2 from
        // https://tools.ietf.org/html/draft-nir-cfrg-chacha20-poly1305-04
        let seed = [0u8; 32];
        let mut rng = ChaChaRng::from_seed(seed);

        let mut results = [0u32; 16];
        for i in results.iter_mut() {
            *i = rng.next_u32();
        }
        let expected = [
            0xade0b876, 0x903df1a0, 0xe56a5d40, 0x28bd8653, 0xb819d2bd, 0x1aed8da0, 0xccef36a8,
            0xc70d778b, 0x7c5941da, 0x8d485751, 0x3fe02477, 0x374ad8b8, 0xf4b8436a, 0x1ca11815,
            0x69b687c3, 0x8665eeb2,
        ];
        assert_eq!(results, expected);

        for i in results.iter_mut() {
            *i = rng.next_u32();
        }
        let expected = [
            0xbee7079f, 0x7a385155, 0x7c97ba98, 0x0d082d73, 0xa0290fcb, 0x6965e348, 0x3e53c612,
            0xed7aee32, 0x7621b729, 0x434ee69c, 0xb03371d5, 0xd539d874, 0x281fed31, 0x45fb0a51,
            0x1f0ae1ac, 0x6f4d794b,
        ];
        assert_eq!(results, expected);
    }

    #[test]
    fn test_chacha_true_values_b() {
        // Test vector 3 from
        // https://tools.ietf.org/html/draft-nir-cfrg-chacha20-poly1305-04
        let seed = [
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 1,
        ];
        let mut rng = ChaChaRng::from_seed(seed);

        // Skip block 0
        for _ in 0..16 {
            rng.next_u32();
        }

        let mut results = [0u32; 16];
        for i in results.iter_mut() {
            *i = rng.next_u32();
        }
        let expected = [
            0x2452eb3a, 0x9249f8ec, 0x8d829d9b, 0xddd4ceb1, 0xe8252083, 0x60818b01, 0xf38422b8,
            0x5aaa49c9, 0xbb00ca8e, 0xda3ba7b4, 0xc4b592d1, 0xfdf2732f, 0x4436274e, 0x2561b3c8,
            0xebdd4aa6, 0xa0136c00,
        ];
        assert_eq!(results, expected);
    }

    #[test]
    fn test_chacha_true_values_c() {
        // Test vector 4 from
        // https://tools.ietf.org/html/draft-nir-cfrg-chacha20-poly1305-04
        let seed = [
            0, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0,
        ];
        let expected = [
            0xfb4dd572, 0x4bc42ef1, 0xdf922636, 0x327f1394, 0xa78dea8f, 0x5e269039, 0xa1bebbc1,
            0xcaf09aae, 0xa25ab213, 0x48a6b46c, 0x1b9d9bcb, 0x092c5be6, 0x546ca624, 0x1bec45d5,
            0x87f47473, 0x96f0992e,
        ];
        let expected_end = 3 * 16;
        let mut results = [0u32; 16];

        // Test block 2 by skipping block 0 and 1
        let mut rng1 = ChaChaRng::from_seed(seed);
        for _ in 0..32 {
            rng1.next_u32();
        }
        for i in results.iter_mut() {
            *i = rng1.next_u32();
        }
        assert_eq!(results, expected);
        assert_eq!(rng1.get_word_pos(), expected_end);

        // Test block 2 by using `set_word_pos`
        let mut rng2 = ChaChaRng::from_seed(seed);
        rng2.set_word_pos(2 * 16);
        for i in results.iter_mut() {
            *i = rng2.next_u32();
        }
        assert_eq!(results, expected);
        assert_eq!(rng2.get_word_pos(), expected_end);

        // Test skipping behaviour with other types
        let mut buf = [0u8; 32];
        rng2.fill_bytes(&mut buf[..]);
        assert_eq!(rng2.get_word_pos(), expected_end + 8);
        rng2.fill_bytes(&mut buf[0..25]);
        assert_eq!(rng2.get_word_pos(), expected_end + 15);
        rng2.next_u64();
        assert_eq!(rng2.get_word_pos(), expected_end + 17);
        rng2.next_u32();
        rng2.next_u64();
        assert_eq!(rng2.get_word_pos(), expected_end + 20);
        rng2.fill_bytes(&mut buf[0..1]);
        assert_eq!(rng2.get_word_pos(), expected_end + 21);
    }

    #[test]
    fn test_chacha_multiple_blocks() {
        let seed = [
            0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 7,
            0, 0, 0,
        ];
        let mut rng = ChaChaRng::from_seed(seed);

        // Store the 17*i-th 32-bit word,
        // i.e., the i-th word of the i-th 16-word block
        let mut results = [0u32; 16];
        for i in results.iter_mut() {
            *i = rng.next_u32();
            for _ in 0..16 {
                rng.next_u32();
            }
        }
        let expected = [
            0xf225c81a, 0x6ab1be57, 0x04d42951, 0x70858036, 0x49884684, 0x64efec72, 0x4be2d186,
            0x3615b384, 0x11cfa18e, 0xd3c50049, 0x75c775f6, 0x434c6530, 0x2c5bad8f, 0x898881dc,
            0x5f1c86d9, 0xc1f8e7f4,
        ];
        assert_eq!(results, expected);
    }

    #[test]
    fn test_chacha_true_bytes() {
        let seed = [0u8; 32];
        let mut rng = ChaChaRng::from_seed(seed);
        let mut results = [0u8; 32];
        rng.fill_bytes(&mut results);
        let expected = [
            118, 184, 224, 173, 160, 241, 61, 144, 64, 93, 106, 229, 83, 134, 189, 40, 189, 210,
            25, 184, 160, 141, 237, 26, 168, 54, 239, 204, 139, 119, 13, 199,
        ];
        assert_eq!(results, expected);
    }

    #[test]
    fn test_chacha_nonce() {
        // Test vector 5 from
        // https://tools.ietf.org/html/draft-nir-cfrg-chacha20-poly1305-04
        // Although we do not support setting a nonce, we try it here anyway so
        // we can use this test vector.
        let seed = [0u8; 32];
        let mut rng = ChaChaRng::from_seed(seed);
        // 96-bit nonce in LE order is: 0,0,0,0, 0,0,0,0, 0,0,0,2
        rng.set_stream(2u64 << (24 + 32));

        let mut results = [0u32; 16];
        for i in results.iter_mut() {
            *i = rng.next_u32();
        }
        let expected = [
            0x374dc6c2, 0x3736d58c, 0xb904e24a, 0xcd3f93ef, 0x88228b1a, 0x96a4dfb3, 0x5b76ab72,
            0xc727ee54, 0x0e0e978a, 0xf3145c95, 0x1b748ea8, 0xf786c297, 0x99c28f5f, 0x628314e8,
            0x398a19fa, 0x6ded1b53,
        ];
        assert_eq!(results, expected);
    }

    #[test]
    fn test_chacha_clone_streams() {
        let seed = [
            0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 7,
            0, 0, 0,
        ];
        let mut rng = ChaChaRng::from_seed(seed);
        let mut clone = rng.clone();
        for _ in 0..16 {
            assert_eq!(rng.next_u64(), clone.next_u64());
        }

        rng.set_stream(51);
        for _ in 0..7 {
            assert!(rng.next_u32() != clone.next_u32());
        }
        clone.set_stream(51); // switch part way through block
        for _ in 7..16 {
            assert_eq!(rng.next_u32(), clone.next_u32());
        }
    }

    #[test]
    fn test_chacha_word_pos_wrap_exact() {
        use super::{BLOCK_WORDS, BUF_BLOCKS};
        let mut rng = ChaChaRng::from_seed(Default::default());
        // refilling the buffer in set_word_pos will wrap the block counter to 0
        let last_block = (1 << 68) - u128::from(BUF_BLOCKS * BLOCK_WORDS);
        rng.set_word_pos(last_block);
        assert_eq!(rng.get_word_pos(), last_block);
    }

    #[test]
    fn test_chacha_word_pos_wrap_excess() {
        use super::BLOCK_WORDS;
        let mut rng = ChaChaRng::from_seed(Default::default());
        // refilling the buffer in set_word_pos will wrap the block counter past 0
        let last_block = (1 << 68) - u128::from(BLOCK_WORDS);
        rng.set_word_pos(last_block);
        assert_eq!(rng.get_word_pos(), last_block);
    }

    #[test]
    fn test_chacha_word_pos_zero() {
        let mut rng = ChaChaRng::from_seed(Default::default());
        assert_eq!(rng.get_word_pos(), 0);
        rng.set_word_pos(0);
        assert_eq!(rng.get_word_pos(), 0);
    }

    #[test]
    fn test_trait_objects() {
        use rand_core::CryptoRng;

        let mut rng1 = ChaChaRng::from_seed(Default::default());
        let rng2 = &mut rng1.clone() as &mut dyn CryptoRng;
        for _ in 0..1000 {
            assert_eq!(rng1.next_u64(), rng2.next_u64());
        }
    }
}
