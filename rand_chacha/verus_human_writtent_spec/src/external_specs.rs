// Trust boundary for the rand_core 0.10.0 dependency
// External trait/type specifications for Generator and BlockRng

use rand_core::block::{BlockRng, Generator};
use rand_core::{SeedableRng, TryRng};
use vstd::prelude::*;

verus! {

// expose the original rand_core traits to verus
// concrete ChaCha implementations supply their own postconditions

#[verifier::external_trait_specification]
pub trait ExAsRef<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: core::convert::AsRef<T>;
}

#[verifier::external_trait_specification]
pub trait ExAsMut<T: core::marker::PointeeSized>: core::marker::PointeeSized {
    type ExternalTraitSpecificationFor: core::convert::AsMut<T>;
}

#[verifier::external_trait_specification]
pub trait ExError: core::fmt::Debug + core::fmt::Display {
    type ExternalTraitSpecificationFor: core::error::Error;
}

#[verifier::external_trait_specification]
pub trait ExGenerator {
    type ExternalTraitSpecificationFor: Generator;
    type Output;
    fn generate(&mut self, output: &mut Self::Output);
}

#[verifier::external_trait_specification]
pub trait ExSeedableRng: Sized {
    type ExternalTraitSpecificationFor: SeedableRng;
    type Seed: Clone + Default + AsRef<[u8]> + AsMut<[u8]>;
    fn from_seed(seed: Self::Seed) -> Self;
}

#[verifier::external_trait_specification]
pub trait ExTryRng {
    type ExternalTraitSpecificationFor: TryRng;
    type Error: core::error::Error;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error>;
    fn try_next_u64(&mut self) -> Result<u64, Self::Error>;
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Self::Error>;
}

// verus rejects transparent external types with private fields
// BlockRng::results is private, make the type external_body to the verifier
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(G)]
pub struct ExBlockRng<G: Generator>(BlockRng<G>);

// accessors for verus to reason about the internal state of BlockRng<G>
pub uninterp spec fn spec_core<G: Generator<Output = [u32; 64]>>(b: &BlockRng<G>) -> G;

pub uninterp spec fn spec_results<G: Generator<Output = [u32; 64]>>(b: &BlockRng<G>) -> Seq<u32>;

pub open spec fn index<G: Generator<Output = [u32; 64]>>(b: &BlockRng<G>) -> usize {
    spec_results(b)[0] as usize
}

pub open spec fn index_ok<G: Generator<Output = [u32; 64]>>(b: &BlockRng<G>) -> bool {
    spec_results(b).len() == 64 && 1 <= index(b) <= 64
}
}

// generate trusted BlockRng contracts for each ChaCha variant
// the original rand_core implementation remains unverified
macro_rules! block_api {
    ($Core:ident, $rounds:expr) => {
        verus! {

        use rand_core::block::BlockRng;
        use crate::external_specs as ext;
        use super::$Core;

        // return the seed stored in the generator core
        pub(crate) open spec fn seed(b: &BlockRng<$Core>) -> Seq<u8> {
            ext::spec_core(b).spec_seed()
        }

        // return the current stream ID
        pub(crate) open spec fn stream(b: &BlockRng<$Core>) -> u64 {
            ext::spec_core(b).spec_stream()
        }

        // return the block counter and buffer index
        pub(crate) open spec fn cursor(b: &BlockRng<$Core>) -> (u64, usize) {
            (ext::spec_core(b).spec_counter(), ext::index(b))
        }

        // check if a buffer is well-formed: the buffer index is valid and unread words are correct
        pub(crate) open spec fn wf(b: &BlockRng<$Core>) -> bool {
            &&& ext::index_ok(b)
            &&& forall |j: int| ext::index(b) as int <= j < 64 ==>
                #[trigger] ext::spec_results(b)[j] == crate::guts::wide(
                    seed(b), stream(b), crate::guts::counter_add(cursor(b).0, -4), $rounds as nat
                )[j]
        }
        
        // return the current absolute word position
        pub(crate) open spec fn pos(b: &BlockRng<$Core>) -> int {
            crate::chacha::raw_pos(cursor(b).0, cursor(b).1)
        }

        // specify the state transition after consuming n words
        pub(crate) open spec fn advance(before: &BlockRng<$Core>, after: &BlockRng<$Core>, n: int) -> bool {
            &&& wf(after)
            &&& seed(after) == seed(before)
            &&& stream(after) == stream(before)
            &&& cursor(after) == crate::chacha::advance_cursor(cursor(before).0, cursor(before).1, n)
            &&& pos(after) % crate::chacha::period() == (pos(before) + n) % crate::chacha::period()
        }

        // return the expected word at the given relative offset
        pub(crate) open spec fn word(b: &BlockRng<$Core>, offset: int) -> u32 {
            crate::chacha::word(seed(b), stream(b), pos(b) + offset, $rounds as nat)
        }

        // return the expected next n bytes in little-endian order
        pub(crate) open spec fn bytes(b: &BlockRng<$Core>, n: nat) -> Seq<u8> {
            crate::chacha::output_bytes(seed(b), stream(b), pos(b), n, $rounds as nat)
        }

        // trusted wrapper for BlockRng::new
        // the returned BlockRng contains the supplied core
        // the counter remains unchanged, and the buffer index is 64 (empty)
        // the returned BlockRng is well-formed
        #[verifier::external_body]
        pub(crate) fn new(core: $Core) -> (r: BlockRng<$Core>)
            ensures
                ext::spec_core(&r) === core,
                cursor(&r) == (core.spec_counter(), 64usize),
                wf(&r),
        { BlockRng::new(core) }

        // trusted wrapper for accessors of the public core field
        // verus needs it because the internal structure of BlockRng is opaque
        #[verifier::external_body]
        pub(crate) fn core(b: &BlockRng<$Core>) -> (r: &$Core)
            ensures *r === ext::spec_core(b),
        { &b.core }

        // trusted wrapper for the core field access and the set_block_pos function call
        // the entire output buffer remains unchanged
        // seed and stream remain unchanged
        // the block counter becomes value, while the buffer index remains unchanged
        #[verifier::external_body]
        pub(crate) fn set_block_pos(b: &mut BlockRng<$Core>, value: u64)
            ensures
                ext::spec_results(final(b)) == ext::spec_results(old(b)),
                seed(final(b)) == seed(old(b)), 
                stream(final(b)) == stream(old(b)),
                cursor(final(b)) == (value, cursor(old(b)).1),
        { b.core.state.set_block_pos(value); }

        // trusted wrapper for the core field access and the set_nonce function call
        // the original buffer must have a valid index
        // the entire output buffer remains unchanged
        // the seed remains unchanged, and the stream ID is updated to value
        // both the block counter and buffer index remain unchanged
        // if the buffer was empty before the operation, it remains well-formed afterward
        #[verifier::external_body]
        pub(crate) fn set_nonce(b: &mut BlockRng<$Core>, value: u64)
            requires ext::index_ok(old(b)),
            ensures
                ext::spec_results(final(b)) == ext::spec_results(old(b)),
                seed(final(b)) == seed(old(b)),
                stream(final(b)) == value,
                cursor(final(b)) == cursor(old(b)),
                cursor(old(b)).1 == 64 ==> wf(final(b)),
        { b.core.state.set_nonce(value); }

        // trusted wrapper for BlockRng::word_offset
        // it returns the number of words consumed within the current buffer, or zero if the buffer is empty
        // the buffer has a valid length and index
        // the output is the current buffer index, except that 64 is mapped to 0
        #[verifier::external_body]
        pub(crate) fn word_offset(b: &BlockRng<$Core>) -> (r: usize)
            requires ext::index_ok(b),
            ensures r == if ext::index(b) == 64 { 0usize } else { ext::index(b) },
        { b.word_offset() }

        // trusted wrapper for BlockRng::reset_and_skip()
        // it discards the existing buffer logically and skip the first n words of a new buffer
        // the existing buffer has a valid length and index
        // the number of words to skip must be smaller than the buffer size
        // the resulting buffer is well-formed
        // the seed and stream remain unchanged
        // the counter and index are updated correctly
        // if n == 0, the entire core remains unchanged
        #[verifier::external_body]
        pub(crate) fn reset_and_skip(b: &mut BlockRng<$Core>, n: usize)
            requires ext::index_ok(old(b)), n < 64,
            ensures
                wf(final(b)), seed(final(b)) == seed(old(b)), stream(final(b)) == stream(old(b)),
                cursor(final(b)) == if n == 0 { (cursor(old(b)).0, 64usize) }
                    else { (crate::guts::counter_add(cursor(old(b)).0, 4), n) },
                n == 0 ==> ext::spec_core(final(b)) === ext::spec_core(old(b)),
                n == 0 ==> forall |j:int| 1 <= j < 64 ==>
                    ext::spec_results(final(b))[j] == ext::spec_results(old(b))[j],
        { b.reset_and_skip(n); }

        // trusted wrapper for BlockRng::next_word
        // the buffer must be well-formed before the operation
        // advances the RNG state by one word
        // returns the correct word
        // preserve the core if no refill is needed
        // preserve the buffer contents if no refill is needed
        #[verifier::external_body]
        pub(crate) fn next_word(b: &mut BlockRng<$Core>) -> (r: u32)
            requires wf(old(b)),
            ensures
                advance(old(b), final(b), 1),
                r == word(old(b), 0),
                ext::index(old(b)) < 64 ==> ext::spec_core(final(b)) === ext::spec_core(old(b)),
                ext::index(old(b)) < 64 ==> forall |j:int| 1 <= j < 64 ==>
                    ext::spec_results(final(b))[j] == ext::spec_results(old(b))[j],
        { b.next_word() }

        // trusted wrapper for BlockRng::next_u64_from_u32
        // the buffer must be well-formed before the operation
        // advance the RNG state by two words
        // return the correct u64 value
        // preserve the core if no refill is needed
        // preserve the buffer contents if no refill is needed
        #[verifier::external_body]
        pub(crate) fn next_u64(b: &mut BlockRng<$Core>) -> (r: u64)
            requires wf(old(b)),
            ensures
                advance(old(b), final(b), 2),
                r == crate::guts::join64(word(old(b), 0), word(old(b), 1)),
                ext::index(old(b)) < 63 ==> ext::spec_core(final(b)) === ext::spec_core(old(b)),
                ext::index(old(b)) < 63 ==> forall |j:int| 1 <= j < 64 ==>
                    ext::spec_results(final(b))[j] == ext::spec_results(old(b))[j],
        { b.next_u64_from_u32() }

        // trusted wrapper for BlockRng::fill_bytes
        // the buffer must be well-formed before the operation
        // advances the RNG state by the number of consumed words
        // ensures the destination contains the correct bytes
        // preserve the entire RNG state if no bytes are requested
        // preserve the core if no refill is needed
        // preserve the buffer contents if no refill is needed
        #[verifier::external_body]
        pub(crate) fn fill_bytes(b: &mut BlockRng<$Core>, dest: &mut [u8])
            requires wf(old(b)),
            ensures
                advance(old(b), final(b), crate::chacha::words_for_bytes(old(dest)@.len() as int)),
                final(dest)@ == bytes(old(b), old(dest)@.len()),
                old(dest)@.len() == 0 ==> *final(b) === *old(b),
                crate::chacha::words_for_bytes(old(dest)@.len() as int) <= 64 - ext::index(old(b)) as int ==>
                    ext::spec_core(final(b)) === ext::spec_core(old(b)),
                crate::chacha::words_for_bytes(old(dest)@.len() as int) <= 64 - ext::index(old(b)) as int ==>
                    forall |j: int| 1 <= j < 64 ==>
                        ext::spec_results(final(b))[j] ==
                        ext::spec_results(old(b))[j],
        { b.fill_bytes(dest); }

        // trusted wrapper for BlockRng::clone
        // the returned BlockRng has the same core and buffer contents as the original
        #[verifier::external_body]
        pub(crate) fn block_clone(b: &BlockRng<$Core>) -> (r: BlockRng<$Core>)
            ensures
                ext::spec_results(&r) == ext::spec_results(b),
                ext::spec_core(&r) === ext::spec_core(b),
        { b.clone() }

        }
    };
}

pub(crate) use block_api;