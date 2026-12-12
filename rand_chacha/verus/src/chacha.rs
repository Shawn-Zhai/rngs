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
        }

        impl Generator for $ChaChaXCore {
            type Output = [u32; 64];

            #[inline]
            fn generate(&mut self, output: &mut Self::Output) {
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
            {
                proof {
                    assert(((0u8 as u32) | ((0u8 as u32) << 8u32) | ((0u8 as u32) << 16u32) | ((0u8 as u32) << 24u32)) == 0u32) by (bit_vector);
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

        impl TryRng for $ChaChaXRng {
            type Error = Infallible;

            #[inline]
            fn try_next_u32(&mut self) -> (r: Result<u32, Infallible>)
                ensures
                    r == Ok::<u32, Infallible>(old(self).output_word(0)),
                    final(self).wf(),
                    final(self).word_pos() % word_pos_modulus() == (old(self).word_pos() + 1)
                        % word_pos_modulus(),
                    final(self).seed() == old(self).seed(),
                    final(self).stream() == old(self).stream(),
            {
                proof {
                    self.lemma_output(1);
                    BlockRng::<$ChaChaXCore>::lemma_steps_1(self.rng.view());
                    assert(self.output_words(1)[0] == self.output_word(0));
                }
                Ok(self.rng.next_word())
            }

            #[inline]
            fn try_next_u64(&mut self) -> (r: Result<u64, Infallible>)
                ensures
                    r == Ok::<u64, Infallible>(
                        crate::simd::join(old(self).output_word(0), old(self).output_word(1)),
                    ),
                    final(self).wf(),
                    final(self).word_pos() % word_pos_modulus() == (old(self).word_pos() + 2)
                        % word_pos_modulus(),
                    final(self).seed() == old(self).seed(),
                    final(self).stream() == old(self).stream(),
            {
                proof {
                    self.lemma_output(2);
                    assert(self.output_words(2)[0] == self.output_word(0));
                    assert(self.output_words(2)[1] == self.output_word(1));
                }
                Ok(self.rng.next_u64_from_u32())
            }

            #[inline]
            fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> (r: Result<(), Infallible>)
                ensures
                    r == Ok::<(), Infallible>(()),
                    final(bytes)@ == crate::simd::le_bytes(
                        old(self).output_words(((old(bytes)@.len() + 3) / 4) as nat),
                    ).take(old(bytes)@.len() as int),
                    final(self).wf(),
                    final(self).word_pos() % word_pos_modulus() == (old(self).word_pos() + (
                    old(bytes)@.len() + 3) / 4) % word_pos_modulus(),
                    final(self).seed() == old(self).seed(),
                    final(self).stream() == old(self).stream(),
            {
                proof {
                    self.lemma_output(((bytes@.len() + 3) / 4) as nat);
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
            {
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
            {
                self.rng.core.state.set_nonce(stream);
                proof {
                    crate::simd::lemma_join_split(stream);
                    assert(BlockRng::<$ChaChaXCore>::view_index(self.rng.view()) >= 64 ==> self.wf()) by {
                        reveal(buf_inv);
                    }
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
            {
                self.rng.core.state.get_nonce()
            }

            /// Get the seed.
            #[inline]
            pub fn get_seed(&self) -> (r: [u8; 32])
                ensures
                    r@ == self.seed(),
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
            // The conversions are verified (below); the comparison `a == b` is the derived
            // `PartialEq` of the abstract state, which Verus does not specify.
            fn eq(&self, rhs: &$ChaChaXRng) -> bool {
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
            // The derived implementations (including `serde`'s) are not verified (see `trusted.rs`).
            #[verifier::external_derive]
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
            }

            impl From<&super::$ChaChaXRng> for $ChaChaXRng {
                // Forget all information about the input except what is necessary to determine the
                // outputs of any sequence of pub API calls.
                fn from(r: &super::$ChaChaXRng) -> (a: Self)
                    ensures
                        a.seed_spec() == r.seed(),
                        a.stream_spec() == r.stream(),
                        a.word_pos_spec() == r.word_pos(),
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

                // The invariant that `TryRng`'s methods may assume (see `trusted.rs`).
                impl crate::trusted::external_specs::TryRngSpecImpl for $ChaChaXRng {
                    open spec fn try_rng_inv(&self) -> bool {
                        self.wf()
                    }
                }

                // The conversions (`From`) and the comparison (`PartialEq`) below are specified
                // by their own `ensures`, not by `vstd`'s generic specifications.
                impl vstd::std_specs::convert::FromSpecImpl<$ChaChaXCore> for $ChaChaXRng {
                    open spec fn obeys_from_spec() -> bool {
                        false
                    }

                    open spec fn from_spec(v: $ChaChaXCore) -> Self {
                        arbitrary()
                    }
                }

                impl vstd::std_specs::cmp::PartialEqSpecImpl for $ChaChaXRng {
                    open spec fn obeys_eq_spec() -> bool {
                        false
                    }

                    open spec fn eq_spec(&self, other: &$ChaChaXRng) -> bool {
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
