//! The trusted base of the verified crate: everything here is assumed, not verified.
//!
//! 1. Specifications of the external traits that the crate implements or calls (`rand_core`'s
//!    `Generator`, `SeedableRng`, `TryRng`, `TryCryptoRng`, and `core::error::Error`, a
//!    supertrait bound). They state what Verus may assume about calls through these traits;
//!    every implementation in this crate is verified against them.
//! 2. Code that Verus cannot verify, moved here unchanged from `chacha.rs` (the `Debug`
//!    implementations, which use `core::fmt`, and the `serde` implementations), and the `Debug`
//!    and `Drop` implementations of the copy of `rand_core`'s `BlockRng` (`block.rs`), copied
//!    from rand_core 0.10.1.
//!
//! Also trusted, but not in this file: the implementations that `#[derive]` generates
//! (`Clone`, `PartialEq`, `Eq` and `Debug` on the crate's types, and `serde`'s `Serialize` and
//! `Deserialize` on the abstract states), which Verus does not verify, and the specifications
//! that `vstd` gives the standard library.

use crate::block::BlockRng;
use crate::chacha::{ChaCha8Core, ChaCha12Core, ChaCha20Core};
use core::fmt;
use rand_core::block::Generator;

#[cfg(feature = "serde")]
use crate::chacha::{ChaCha8Rng, ChaCha12Rng, ChaCha20Rng, abstract8, abstract12, abstract20};
#[cfg(feature = "serde")]
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// The specifications of the external traits. Like `vstd`'s specifications of the standard
/// library, they exist only for verification (`verus_keep_ghost`); a normal build does not
/// contain them.
#[cfg(verus_keep_ghost)]
pub mod external_specs {
    use rand_core::block::Generator;
    use vstd::prelude::*;

    verus! {

    /// `core::error::Error`, the bound on `TryRng::Error`. No methods are used.
    #[verifier::external_trait_specification]
    pub trait ExError: core::fmt::Debug + core::fmt::Display {
        type ExternalTraitSpecificationFor: core::error::Error;
    }

    /// `core::convert::AsRef` and `AsMut`, bounds on `SeedableRng::Seed`. No methods are used.
    #[verifier::external_trait_specification]
    pub trait ExAsRef<T: core::marker::PointeeSized>: core::marker::PointeeSized {
        type ExternalTraitSpecificationFor: core::convert::AsRef<T>;
    }

    #[verifier::external_trait_specification]
    pub trait ExAsMut<T: core::marker::PointeeSized>: core::marker::PointeeSized {
        type ExternalTraitSpecificationFor: core::convert::AsMut<T>;
    }

    /// `rand_core::block::Generator`.
    ///
    /// Assumed: `generate` is a function of the generator's state, which it advances. Each
    /// implementation defines the new state (`generate_next`) and the block (`generate_output`)
    /// and is verified to meet this specification.
    #[verifier::external_trait_specification]
    #[verifier::external_trait_extension(GeneratorSpec via GeneratorSpecImpl)]
    pub trait ExGenerator {
        type ExternalTraitSpecificationFor: Generator;

        type Output;

        /// The state after `generate`.
        spec fn generate_next(&self) -> &Self;

        /// The block that `generate` writes.
        spec fn generate_output(&self) -> Self::Output;

        fn generate(&mut self, output: &mut Self::Output)
            ensures
                &*final(self) == old(self).generate_next(),
                *final(output) == old(self).generate_output(),
        ;

        fn drop(&mut self, output: &mut Self::Output);
    }

    /// `rand_core::SeedableRng`. Only `from_seed` is implemented here (the provided methods are
    /// not called by verified code); each implementation specifies its result.
    #[verifier::external_trait_specification]
    pub trait ExSeedableRng: Sized {
        type ExternalTraitSpecificationFor: rand_core::SeedableRng;

        type Seed: Clone + Default + AsRef<[u8]> + AsMut<[u8]>;

        fn from_seed(seed: Self::Seed) -> Self;
    }

    /// `rand_core::TryRng`.
    ///
    /// Assumed: `try_fill_bytes` is only called on values that satisfy the implementation's
    /// structural invariant `try_rng_inv`, and it preserves it. For the RNGs of this crate, the
    /// invariant is that the read index of the block buffer is in `1..=64` (`index_ok`): with an
    /// index outside that range and an empty destination, `BlockRng::fill_bytes` (rand_core's, and
    /// the copy in `block.rs`) fails a `debug_assert!`. Every constructor and every `&mut self`
    /// method of these types is verified to establish or keep the invariant, and their fields are
    /// private, so the (unverified) callers in `rand_core` and in user code cannot break it. (A
    /// Verus type invariant would check this, but it requires the functions that mutate the fields
    /// to be `no_unwind`, which `vstd` does not provide for slice indexing or `copy_from_slice`.)
    ///
    /// `try_next_u32` and `try_next_u64` need no assumption: they are verified for every state.
    /// The functional guarantees of all three (the outputs are the keystream) are stated by each
    /// implementation, conditional on its full invariant `wf`, as in the developer's
    /// specification.
    #[verifier::external_trait_specification]
    #[verifier::external_trait_extension(TryRngSpec via TryRngSpecImpl)]
    pub trait ExTryRng {
        type ExternalTraitSpecificationFor: rand_core::TryRng;

        type Error: core::error::Error;

        spec fn try_rng_inv(&self) -> bool;

        fn try_next_u32(&mut self) -> Result<u32, Self::Error>;

        fn try_next_u64(&mut self) -> Result<u64, Self::Error>;

        fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Self::Error>
            requires
                old(self).try_rng_inv(),
            ensures
                final(self).try_rng_inv(),
        ;
    }

    /// `rand_core::TryCryptoRng`, a marker trait.
    #[verifier::external_trait_specification]
    pub trait ExTryCryptoRng: rand_core::TryRng {
        type ExternalTraitSpecificationFor: rand_core::TryCryptoRng;
    }

    } // verus!
}

// --------------------------------------------------------------- code that is not verified

// Custom Debug implementation that does not expose the contents of `results`.
// (rand_core 0.10.1, `impl Debug for BlockRng`.)
impl<G> fmt::Debug for BlockRng<G>
where
    G: Generator + fmt::Debug,
{
    fn fmt(&self, fmt: &mut fmt::Formatter) -> fmt::Result {
        fmt.debug_struct("BlockRng")
            .field("core", &self.core)
            .finish_non_exhaustive()
    }
}

// (rand_core 0.10.1, `impl Drop for BlockRng`; Verus requires `Drop` implementations to be
// `opens_invariants none`, which `Generator::drop` is not specified to be. For the generators of
// this crate, `Generator::drop` is the trait's default, which does nothing.)
impl<G: Generator> Drop for BlockRng<G> {
    fn drop(&mut self) {
        self.core.drop(&mut self.results);
    }
}

// From `chacha_impl!` in chacha.rs: formatting is not supported by Verus.
macro_rules! chacha_debug_impl {
    ($ChaChaXCore:ident) => {
        // Custom Debug implementation that does not expose the internal state
        impl fmt::Debug for $ChaChaXCore {
            fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
                write!(f, "ChaChaXCore {{}}")
            }
        }
    };
}

chacha_debug_impl!(ChaCha20Core);
chacha_debug_impl!(ChaCha12Core);
chacha_debug_impl!(ChaCha8Core);

// From `chacha_impl!` in chacha.rs: the `serde` traits (and the closure passed to `map`) are
// not supported by Verus. The conversions to and from the abstract state that they use are
// verified (`chacha.rs`).
macro_rules! chacha_serde_impl {
    ($ChaChaXRng:ident, $abst:ident) => {
        #[cfg(feature = "serde")]
        impl Serialize for $ChaChaXRng {
            fn serialize<S>(&self, s: S) -> Result<S::Ok, S::Error>
            where
                S: Serializer,
            {
                $abst::$ChaChaXRng::from(self).serialize(s)
            }
        }
        #[cfg(feature = "serde")]
        impl<'de> Deserialize<'de> for $ChaChaXRng {
            fn deserialize<D>(d: D) -> Result<Self, D::Error>
            where
                D: Deserializer<'de>,
            {
                $abst::$ChaChaXRng::deserialize(d).map(|x| Self::from(&x))
            }
        }
    };
}

chacha_serde_impl!(ChaCha20Rng, abstract20);
chacha_serde_impl!(ChaCha12Rng, abstract12);
chacha_serde_impl!(ChaCha8Rng, abstract8);
