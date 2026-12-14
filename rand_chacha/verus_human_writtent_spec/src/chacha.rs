// Copyright 2018 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

//! The ChaCha random number generator.

use crate::guts::ChaCha;
use core::convert::Infallible;
use core::fmt;
use rand_core::block::{BlockRng, Generator};
use rand_core::{SeedableRng, TryCryptoRng, TryRng};

// #[cfg(feature = "serde")]
// use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::external_specs as ext;
use vstd::prelude::*;

verus! {

// NB. this must remain consistent with some currently hard-coded numbers in this module
const BUF_BLOCKS: u8 = 4;
// number of 32-bit words per ChaCha block (fixed by algorithm definition)
const BLOCK_WORDS: u8 = 16;

// number of words in a complete counter cycle (2^68)
pub open spec fn period() -> int {
    295147905179352825856int
}

// return the word position reported by the original getter
pub open spec fn raw_pos(c: u64, index: usize) -> int {
    if index == 64 {
        (c as int) * 16
    } else {
        (crate::guts::counter_add(c, -4) as int) * 16 + index as int
    }
}

// return the counter and buffer index after seeking to word p
pub open spec fn seek_cursor(p: int) -> (u64, usize) {
    let q = p % period();
    let b = (q / 16) as u64;
    let i = (q % 16) as usize;
    if i == 0 {
        (b, 64usize)
    } else {
        (crate::guts::counter_add(b, 4), i)
    }
}

// return the counter and buffer index after consuming n words
pub open spec fn advance_cursor(c: u64, i: usize, n: int) -> (u64, usize) {
    if n <= 64 - i as int {
        (c, (i as int + n) as usize)
    } else {
        let left = n - (64 - i as int);
        (crate::guts::counter_add(c, 4 * ((left + 63) / 64)),
         (((left - 1) % 64) + 1) as usize)
    }
}

// return the cursor after changing the stream and refreshing the buffer
pub open spec fn stream_cursor(c: u64, i: usize) -> (u64, usize) {
    if i == 64 { (c, i) } else { seek_cursor(raw_pos(c, i)) }
}

// specify the output word at absolute position p
pub open spec fn word(seed: Seq<u8>, s: u64, p: int, r: nat) -> u32 {
    let q = p % period();
    crate::guts::block(seed, s, (q / 16) as u64, r)[q % 16]
}

// specify n output bytes starting at a word position p
pub open spec fn output_bytes(
    seed: Seq<u8>, s: u64, p: int, n: nat, r: nat
) -> Seq<u8> {
    Seq::new(n, |j: int| {
        let word_pos = p + j / 4;
        let byte_index = j % 4;
        let w = word(seed, s, word_pos, r);
        crate::guts::byte(w, byte_index)
    })
}

// number of whole words consumed when filling n bytes
pub open spec fn words_for_bytes(n: int) -> int {
    (n + 3) / 4
}

}

macro_rules! chacha_impl {
    ($ChaChaXCore:ident, $ChaChaXRng:ident, $rounds:expr, $doc:expr, $abst:ident,) => {
        verus! {
        
        #[doc=$doc]
        #[derive(Clone, PartialEq, Eq)]
        pub struct $ChaChaXCore {
            state: ChaCha,
        }

        // Custom Debug implementation that does not expose the internal state
        #[verifier::external]
        impl fmt::Debug for $ChaChaXCore {
            fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
                write!(f, "ChaChaXCore {{}}")
            }
        }

        // expose the abstract core state and specify its initialization condition
        impl $ChaChaXCore {
            pub closed spec fn spec_seed(&self) -> Seq<u8> {
                self.state.spec_seed()
            }

            pub closed spec fn spec_counter(&self) -> u64 {
                self.state.spec_counter()
            }

            pub closed spec fn spec_stream(&self) -> u64 {
                self.state.spec_nonce()
            }

            pub open spec fn initialized(&self, seed: Seq<u8>) -> bool {
                &&& self.spec_seed() == seed
                &&& self.spec_counter() == 0
                &&& self.spec_stream() == 0
            }
        }

        impl Generator for $ChaChaXCore {
            type Output = [u32; 64];

            // generate four consecutive ChaCha blocks and advance the block counter
            #[inline]
            fn generate(&mut self, output: &mut Self::Output)
                ensures
                    final(self).spec_seed() == old(self).spec_seed(),
                    final(self).spec_stream() == old(self).spec_stream(),
                    final(self).spec_counter() == crate::guts::counter_add(old(self).spec_counter(), 4),
                    final(output)@ == crate::guts::wide(
                        old(self).spec_seed(), old(self).spec_stream(),
                        old(self).spec_counter(), $rounds as nat
                    ),
            {
                assume(false);
                self.state.refill4($rounds, output);
            }
        }

        impl SeedableRng for $ChaChaXCore {
            type Seed = [u8; 32];

            // initialize the core from a 32-byte seed with zero counter and stream ID
            #[inline]
            fn from_seed(seed: Self::Seed) -> (r: Self)
                ensures r.initialized(seed@),
            {
                assume(false);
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

            // returns the underlying 32-byte seed
            pub closed spec fn spec_seed(&self) -> Seq<u8> {
                $abst::seed(&self.rng)
            }

            // return the current stream ID
            pub closed spec fn spec_stream(&self) -> u64 {
                $abst::stream(&self.rng)
            }

            // returns the block counter and buffer index
            pub closed spec fn cursor(&self) -> (u64, usize) {
                $abst::cursor(&self.rng)
            }

            // checks whether the RNG buffer is well-formed
            pub closed spec fn wf(&self) -> bool {
                $abst::wf(&self.rng)
            }

            // checks whether the buffer index is valid
            pub closed spec fn index_ok(&self) -> bool {
                ext::index_ok(&self.rng)
            }

            // specify the initial RNG state with the given seed and an empty buffer
            pub open spec fn initialized(&self, seed: Seq<u8>) -> bool {
                &&& self.wf()
                &&& self.spec_seed() == seed
                &&& self.spec_stream() == 0
                &&& self.cursor() == (0u64, 64usize)
            }

            // returns the word position reported by the original getter
            pub open spec fn spec_word_pos(&self) -> int {
                crate::chacha::raw_pos(self.cursor().0, self.cursor().1)
            }

            // return the word position modulo the complete counter period
            pub open spec fn canonical_pos(&self) -> int {
                self.spec_word_pos() % crate::chacha::period()
            }

            // specify the RNG state after consuming n words
            pub open spec fn advance(&self, after: &Self, n: int) -> bool {
                &&& after.wf()
                &&& after.spec_seed() == self.spec_seed()
                &&& after.spec_stream() == self.spec_stream()
                &&& after.cursor() == crate::chacha::advance_cursor(self.cursor().0, self.cursor().1, n)
                &&& after.canonical_pos() == (self.canonical_pos() + n) % crate::chacha::period()
            }

            // check whether two RNGs have the same abstract state
            pub open spec fn same_abstract(&self, other: &Self) -> bool {
                &&& self.spec_seed() == other.spec_seed()
                &&& self.spec_stream() == other.spec_stream()
                &&& self.spec_word_pos() == other.spec_word_pos()
            }

            // specify the next 32-bit output word
            pub open spec fn next_word_spec(&self) -> u32 {
                crate::chacha::word(
                    self.spec_seed(),
                    self.spec_stream(),
                    self.spec_word_pos(),
                    $rounds as nat
                )
            }

            // specify the next 64-bit output from two consecutive words
            pub open spec fn next_u64_spec(&self) -> u64 {
                crate::guts::join64(
                    self.next_word_spec(),
                    crate::chacha::word(
                        self.spec_seed(),
                        self.spec_stream(),
                        self.spec_word_pos() + 1,
                        $rounds as nat
                    )
                )
            }

            // specify n output bytes starting at the current word position
            pub open spec fn bytes_spec(&self, n: nat) -> Seq<u8> {
                crate::chacha::output_bytes(
                    self.spec_seed(),
                    self.spec_stream(),
                    self.spec_word_pos(),
                    n,
                    $rounds as nat
                )
            }
        }

        impl SeedableRng for $ChaChaXRng {
            type Seed = [u8; 32];

            #[inline]
            fn from_seed(seed: Self::Seed) -> (r: Self)
                ensures r.initialized(seed@),
            {
                assume(false);
                let core = $ChaChaXCore::from_seed(seed);
                Self {
                    rng: $abst::new(core),
                }
            }
        }

        // trait implementations cannot strengthen the trait's preconditions
        // functional guarantees are conditional on a well-formed input state
        impl TryRng for $ChaChaXRng {
            type Error = Infallible;

            // return the next 32-bit word and advance the RNG by one word
            #[inline]
            fn try_next_u32(&mut self) -> (r: Result<u32, Infallible>)
                ensures
                    r.is_ok(),
                    old(self).wf() ==> old(self).advance(final(self), 1),
                    old(self).wf() ==> r == Ok(old(self).next_word_spec()),
            {
                assume(false);
                Ok($abst::next_word(&mut self.rng))
            }

            // return the next 64-bit value and advance the RNG by two words
            #[inline]
            fn try_next_u64(&mut self) -> (r: Result<u64, Infallible>)
                ensures
                    r.is_ok(),
                    old(self).wf() ==> old(self).advance(final(self), 2),
                    old(self).wf() ==> r == Ok(old(self).next_u64_spec()),
            {
                assume(false);
                Ok($abst::next_u64(&mut self.rng))
            }

            // fill the destination with random bytes and advance the RNG accordingly
            #[inline]
            fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> (r: Result<(), Infallible>)
                ensures
                    r == Ok(()),
                    old(self).wf() ==> old(self).advance(
                        final(self), crate::chacha::words_for_bytes(old(bytes)@.len() as int)
                    ),
                    old(self).wf() ==> final(bytes)@ == old(self).bytes_spec(old(bytes)@.len()),
            {
                assume(false);
                Ok($abst::fill_bytes(&mut self.rng, bytes))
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
                requires self.index_ok(),
                ensures r as int == self.spec_word_pos(),
            {
                assume(false);
                let mut block_counter = $abst::core(&self.rng).state.get_block_pos();
                if $abst::word_offset(&self.rng) != 0 {
                    block_counter = block_counter.wrapping_sub(BUF_BLOCKS as u64);
                }
                let word_pos = u128::from(block_counter) * u128::from(BLOCK_WORDS);
                word_pos + $abst::word_offset(&self.rng) as u128
            }

            /// Set the offset from the start of the stream, in 32-bit words.
            ///
            /// As with `get_word_pos`, we use a 68-bit number. Since the generator
            /// simply cycles at the end of its period (1 ZiB), we ignore the upper
            /// 60 bits.
            #[inline]
            pub fn set_word_pos(&mut self, word_offset: u128)
                requires old(self).index_ok(),
                ensures
                    final(self).wf(),
                    final(self).spec_seed() == old(self).spec_seed(),
                    final(self).spec_stream() == old(self).spec_stream(),
                    final(self).cursor() == crate::chacha::seek_cursor(word_offset as int),
                    final(self).spec_word_pos() == (word_offset as int) % crate::chacha::period(),
            {
                assume(false);
                let block = (word_offset / u128::from(BLOCK_WORDS)) as u64;
                $abst::set_block_pos(&mut self.rng, block);
                $abst::reset_and_skip(&mut self.rng, (word_offset % u128::from(BLOCK_WORDS)) as usize);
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
                requires old(self).wf(),
                ensures
                    final(self).wf(),
                    final(self).spec_seed() == old(self).spec_seed(),
                    final(self).spec_stream() == stream,
                    final(self).cursor() == crate::chacha::stream_cursor(old(self).cursor().0, old(self).cursor().1),
                    final(self).canonical_pos() == old(self).canonical_pos(),
                    final(self).spec_word_pos() == old(self).canonical_pos(),
            {
                assume(false);
                $abst::set_nonce(&mut self.rng, stream);
                if $abst::word_offset(&self.rng) != 0 {
                    let wp = self.get_word_pos();
                    self.set_word_pos(wp);
                }
            }

            /// Get the stream number.
            #[inline]
            pub fn get_stream(&self) -> (r: u64)
                ensures r == self.spec_stream(),
            {
                assume(false);
                $abst::core(&self.rng).state.get_nonce()
            }

            /// Get the seed.
            #[inline]
            pub fn get_seed(&self) -> (r: [u8; 32])
                ensures r@ == self.spec_seed(),
            {
                assume(false);
                $abst::core(&self.rng).state.get_seed()
            }
        }

        #[verifier::external]
        impl TryCryptoRng for $ChaChaXRng {}

        impl From<$ChaChaXCore> for $ChaChaXRng {

            // convert an existing core into a buffered RNG with an initially empty buffer
            fn from(core: $ChaChaXCore) -> (r: Self)
                ensures
                    r.wf(),
                    r.spec_seed() == core.spec_seed(),
                    r.spec_stream() == core.spec_stream(),
                    r.cursor() == (core.spec_counter(), 64usize),
            {
                assume(false);
                $ChaChaXRng {
                    rng: $abst::new(core),
                }
            }
        }

        impl PartialEq<$ChaChaXRng> for $ChaChaXRng {

            // compare two RNGs by their seed, stream ID, and word position.
            fn eq(&self, other: &$ChaChaXRng) -> (r: bool)
                ensures self.index_ok() && other.index_ok() ==> r == self.same_abstract(other),
            {
                assume(false);
                let a: $abst::$ChaChaXRng = self.into();
                let b: $abst::$ChaChaXRng = other.into();
                a == b
            }
        }

        impl Eq for $ChaChaXRng {}

        }

        // #[cfg(feature = "serde")]
        // impl Serialize for $ChaChaXRng {
        //     fn serialize<S>(&self, s: S) -> Result<S::Ok, S::Error>
        //     where
        //         S: Serializer,
        //     {
        //         $abst::$ChaChaXRng::from(self).serialize(s)
        //     }
        // }
        // #[cfg(feature = "serde")]
        // impl<'de> Deserialize<'de> for $ChaChaXRng {
        //     fn deserialize<D>(d: D) -> Result<Self, D::Error>
        //     where
        //         D: Deserializer<'de>,
        //     {
        //         $abst::$ChaChaXRng::deserialize(d).map(|x| Self::from(&x))
        //     }
        // }

        mod $abst {
            // #[cfg(feature = "serde")]
            // use serde::{Deserialize, Serialize};
            use vstd::prelude::*;
            crate::external_specs::block_api!($ChaChaXCore, $rounds);

            verus! {

            // The abstract state of a ChaCha stream, independent of implementation choices. The
            // comparison and serialization of this object is considered a semver-covered part of
            // the API.
            #[derive(Debug, PartialEq, Eq)]
            // #[cfg_attr(feature = "serde", derive(Serialize, Deserialize))]
            pub(crate) struct $ChaChaXRng {
                seed: [u8; 32],
                stream: u64,
                word_pos: u128,
            }

            // expose the seed, stream ID, and word position of the abstract RNG state
            impl $ChaChaXRng {
                pub closed spec fn spec_seed(&self) -> Seq<u8> {
                    self.seed@
                }

                pub closed spec fn spec_stream(&self) -> u64 {
                    self.stream
                }

                pub closed spec fn pos(&self) -> int {
                    self.word_pos as int
                }
            }

            impl From<&super::$ChaChaXRng> for $ChaChaXRng {
                // Forget all information about the input except what is necessary to determine the
                // outputs of any sequence of pub API calls.

                // extract the abstract state from a concrete RNG
                fn from(r: &super::$ChaChaXRng) -> (a: Self)
                    ensures
                        a.spec_seed() == r.spec_seed(),
                        a.spec_stream() == r.spec_stream(),
                        r.index_ok() ==> a.pos() == r.spec_word_pos(),
                {
                    assume(false);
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
                        r.spec_seed() == a.spec_seed(),
                        r.spec_stream() == a.spec_stream(),
                        r.spec_word_pos() == a.pos() % crate::chacha::period(),
                {
                    assume(false);
                    use rand_core::SeedableRng;
                    let mut r = Self::from_seed(a.seed);
                    r.set_stream(a.stream);
                    r.set_word_pos(a.word_pos);
                    r
                }
            }

            }
        }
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
