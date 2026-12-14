// Copyright 2019 The CryptoCorrosion Contributors
// Copyright 2020 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

//! A portable, verified implementation of the part of the `ppv-lite86` API that `guts` uses.
//!
//! `ppv-lite86` selects, at run time, among SSE2/SSSE3/SSE4.1/AVX/AVX2 back-ends built on
//! `unsafe` intrinsics, which Verus cannot verify. This module replaces them with plain scalar
//! code that has the same semantics as `ppv-lite86`'s own portable back-end (`generic.rs` and
//! `soft.rs`): the same types (`u32x4`, `u64x2`, `u32x4x4`, `u64x2x4`, `vec128_storage`,
//! `vec512_storage`), traits and method names, so the generic code in `guts` is unchanged.
//!
//! Every vector value has a specification view, `words()`: its 32-bit words in memory order, with
//! 64-bit lanes split little-endian, as on the little-endian targets where `guts` reinterprets
//! `u32x4` values as `u64x2`. The trait methods are specified in terms of `words()`, so code that
//! is generic over `Machine` is verified for every machine that satisfies them.

#![allow(non_camel_case_types)]

use core::ops::{Add, AddAssign, BitXor};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------------- word-level specs

/// Low 32 bits of a 64-bit lane.
pub open spec fn lo(x: u64) -> u32 {
    x as u32
}

/// High 32 bits of a 64-bit lane.
pub open spec fn hi(x: u64) -> u32 {
    (x >> 32u64) as u32
}

/// A 64-bit lane from its little-endian halves.
pub open spec fn join(l: u32, h: u32) -> u64 {
    (l as u64) | ((h as u64) << 32u64)
}

pub proof fn lemma_split_join(l: u32, h: u32)
    ensures
        lo(join(l, h)) == l,
        hi(join(l, h)) == h,
{
    assert(((l as u64) | ((h as u64) << 32u64)) as u32 == l) by (bit_vector);
    assert((((l as u64) | ((h as u64) << 32u64)) >> 32u64) as u32 == h) by (bit_vector);
}

pub proof fn lemma_join_split(x: u64)
    ensures
        join(lo(x), hi(x)) == x,
{
    assert(((x as u32) as u64) | ((((x >> 32u64) as u32) as u64) << 32u64) == x) by (bit_vector);
}

/// Word-wise wrapping addition.
pub open spec fn add_words(a: Seq<u32>, b: Seq<u32>) -> Seq<u32> {
    Seq::new(a.len(), |i: int| a[i].wrapping_add(b[i]))
}

/// Word-wise exclusive or.
pub open spec fn xor_words(a: Seq<u32>, b: Seq<u32>) -> Seq<u32> {
    Seq::new(a.len(), |i: int| a[i] ^ b[i])
}

/// Every word rotated right by `n` bits.
pub open spec fn rotr_words(a: Seq<u32>, n: u32) -> Seq<u32> {
    Seq::new(a.len(), |i: int| a[i].rotate_right(n))
}

/// Within each 128-bit lane (four words), word `i` becomes word `(i + k) % 4` of the input.
pub open spec fn rot_lanes(a: Seq<u32>, k: int) -> Seq<u32> {
    Seq::new(a.len(), |i: int| a[i - i % 4 + (i % 4 + k) % 4])
}

/// Lane-wise 64-bit wrapping addition of two word sequences (pairs of little-endian words).
pub open spec fn add64_words(a: Seq<u32>, b: Seq<u32>) -> Seq<u32> {
    Seq::new(
        a.len(),
        |i: int|
            {
                let j = i - i % 2;
                let s = join(a[j], a[j + 1]).wrapping_add(join(b[j], b[j + 1]));
                if i % 2 == 0 {
                    lo(s)
                } else {
                    hi(s)
                }
            },
    )
}

/// The `l`-th 128-bit lane (four words).
pub open spec fn lane(s: Seq<u32>, l: int) -> Seq<u32> {
    s.subrange(4 * l, 4 * l + 4)
}

/// The little-endian word made of bytes `4 * i .. 4 * i + 4`.
pub open spec fn le_word(b: Seq<u8>, i: int) -> u32 {
    (b[4 * i] as u32) | ((b[4 * i + 1] as u32) << 8u32) | ((b[4 * i + 2] as u32) << 16u32) | ((
    b[4 * i + 3] as u32) << 24u32)
}

/// Bytes read as little-endian words.
pub open spec fn le_words(b: Seq<u8>) -> Seq<u32> {
    Seq::new(b.len() / 4, |i: int| le_word(b, i))
}

/// Byte `j` (`0..4`) of `x` in little-endian order.
pub open spec fn byte_of(x: u32, j: int) -> u8 {
    if j == 0 {
        (x & 0xff) as u8
    } else if j == 1 {
        ((x >> 8u32) & 0xff) as u8
    } else if j == 2 {
        ((x >> 16u32) & 0xff) as u8
    } else {
        ((x >> 24u32) & 0xff) as u8
    }
}

/// Words written as little-endian bytes.
pub open spec fn le_bytes(w: Seq<u32>) -> Seq<u8> {
    Seq::new(4 * w.len(), |k: int| byte_of(w[k / 4], k % 4))
}

/// Reading a word from four bytes and writing it back gives the same bytes.
pub proof fn lemma_le_word_bytes(b0: u8, b1: u8, b2: u8, b3: u8)
    ensures
        ({
            let w = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32)
                << 24u32);
            &&& byte_of(w, 0) == b0
            &&& byte_of(w, 1) == b1
            &&& byte_of(w, 2) == b2
            &&& byte_of(w, 3) == b3
        }),
{
    assert((((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32)
        << 24u32)) & 0xff) as u8 == b0) by (bit_vector);
    assert(((((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32)
        << 24u32)) >> 8u32) & 0xff) as u8 == b1) by (bit_vector);
    assert(((((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32)
        << 24u32)) >> 16u32) & 0xff) as u8 == b2) by (bit_vector);
    assert(((((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32)
        << 24u32)) >> 24u32) & 0xff) as u8 == b3) by (bit_vector);
}

/// Bytes -> words -> bytes is the identity.
pub proof fn lemma_le_bytes_words(b: Seq<u8>)
    requires
        b.len() % 4 == 0,
    ensures
        le_bytes(le_words(b)) == b,
{
    assert forall|k: int| 0 <= k < b.len() implies #[trigger] le_bytes(le_words(b))[k] == b[k] by {
        let i = k / 4;
        lemma_le_word_bytes(b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]);
    }
    assert(le_bytes(le_words(b)) =~= b);
}

// ------------------------------------------------------------------------------------ traits

/// The specification view of a vector value: its words in memory order.
pub trait Words: Sized {
    spec fn words(self) -> Seq<u32>;
}

/// Arrays of lanes, as accepted by `MultiLane` and `Vector`.
pub trait Lanes: Sized {
    spec fn lanes_words(self) -> Seq<u32>;
}

impl Lanes for [u32; 4] {
    open spec fn lanes_words(self) -> Seq<u32> {
        self@
    }
}

impl Lanes for [u32; 16] {
    open spec fn lanes_words(self) -> Seq<u32> {
        self@
    }
}

impl Lanes for [u64; 2] {
    open spec fn lanes_words(self) -> Seq<u32> {
        seq![lo(self[0]), hi(self[0]), lo(self[1]), hi(self[1])]
    }
}

impl<V: Words> Lanes for [V; 4] {
    open spec fn lanes_words(self) -> Seq<u32> {
        self[0].words() + self[1].words() + self[2].words() + self[3].words()
    }
}

/// Elements of a `Vec4`.
pub trait Word32: Sized {
    spec fn word(self) -> u32;
}

impl Word32 for u32 {
    open spec fn word(self) -> u32 {
        self
    }
}

pub trait Store<S: Words>: Words {
    fn unpack(p: S) -> (r: Self)
        ensures
            r.words() == p.words(),
    ;
}

/// A vector composed of multiple 128-bit lanes.
pub trait MultiLane<L: Lanes>: Words {
    /// Split a multi-lane vector into single-lane vectors.
    fn to_lanes(self) -> (r: L)
        ensures
            r.lanes_words() == self.words(),
    ;

    /// Build a multi-lane vector from individual lanes.
    fn from_lanes(lanes: L) -> (r: Self)
        ensures
            r.words() == lanes.lanes_words(),
    ;
}

pub trait Vector<T: Lanes>: Words {
    fn to_scalars(self) -> (r: T)
        ensures
            r.lanes_words() == self.words(),
    ;
}

/// A vector composed of four elements.
pub trait Vec4<W: Word32>: Words {
    fn extract(self, i: u32) -> (r: W)
        requires
            i < 4,
            self.words().len() == 4,
        ensures
            r.word() == self.words()[i as int],
    ;

    fn insert(self, w: W, i: u32) -> (r: Self)
        requires
            i < 4,
            self.words().len() == 4,
        ensures
            r.words() == self.words().update(i as int, w.word()),
    ;
}

pub trait Vec4Ext<W>: Words {
    fn transpose4(a: Self, b: Self, c: Self, d: Self) -> (r: (Self, Self, Self, Self))
        requires
            a.words().len() == 16,
            b.words().len() == 16,
            c.words().len() == 16,
            d.words().len() == 16,
        ensures
            r.0.words() == lane(a.words(), 0) + lane(b.words(), 0) + lane(c.words(), 0) + lane(
                d.words(),
                0,
            ),
            r.1.words() == lane(a.words(), 1) + lane(b.words(), 1) + lane(c.words(), 1) + lane(
                d.words(),
                1,
            ),
            r.2.words() == lane(a.words(), 2) + lane(b.words(), 2) + lane(c.words(), 2) + lane(
                d.words(),
                2,
            ),
            r.3.words() == lane(a.words(), 3) + lane(b.words(), 3) + lane(c.words(), 3) + lane(
                d.words(),
                3,
            ),
    ;
}

pub trait StoreBytes: Words {
    /// `ppv-lite86`: `unsafe_read_le`.
    fn read_le_bytes(input: &[u8]) -> (r: Self)
        requires
            input@.len() == 16,
        ensures
            r.words() == le_words(input@),
    ;

    fn write_le(self, out: &mut [u8])
        requires
            old(out)@.len() == 16,
            self.words().len() == 4,
        ensures
            final(out)@ == le_bytes(self.words()),
    ;
}

pub trait RotateEachWord32: Words {
    fn rotate_each_word_right16(self) -> (r: Self)
        ensures
            r.words() == rotr_words(self.words(), 16),
    ;

    fn rotate_each_word_right20(self) -> (r: Self)
        ensures
            r.words() == rotr_words(self.words(), 20),
    ;

    fn rotate_each_word_right24(self) -> (r: Self)
        ensures
            r.words() == rotr_words(self.words(), 24),
    ;

    fn rotate_each_word_right25(self) -> (r: Self)
        ensures
            r.words() == rotr_words(self.words(), 25),
    ;
}

/// A vector composed one or more lanes each composed of four words.
pub trait LaneWords4: Words {
    fn shuffle_lane_words1230(self) -> (r: Self)
        ensures
            r.words() == rot_lanes(self.words(), 3),
    ;

    fn shuffle_lane_words2301(self) -> (r: Self)
        ensures
            r.words() == rot_lanes(self.words(), 2),
    ;

    fn shuffle_lane_words3012(self) -> (r: Self)
        ensures
            r.words() == rot_lanes(self.words(), 1),
    ;
}

/// Word-wise (32-bit) wrapping addition: `+` and `+=`.
pub trait ArithOps: Add<Output = Self> + AddAssign + Sized + Copy + Clone + Words {
    proof fn lemma_arith_ops()
        ensures
            <Self as vstd::std_specs::ops::AddSpec>::obeys_add_spec(),
            <Self as vstd::std_specs::ops::AddAssignSpec>::obeys_add_assign_spec(),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::AddSpec>::add_req(a, b)]
                <Self as vstd::std_specs::ops::AddSpec>::add_req(a, b),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::AddAssignSpec>::add_assign_req(&a, b)]
                <Self as vstd::std_specs::ops::AddAssignSpec>::add_assign_req(&a, b),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::AddSpec>::add_spec(a, b)]
                a.words().len() == b.words().len() ==> <Self as vstd::std_specs::ops::AddSpec>::add_spec(
                    a,
                    b,
                ).words() == add_words(a.words(), b.words()),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::AddAssignSpec>::add_assign_spec(&a, b)]
                a.words().len() == b.words().len() ==> (*<Self as vstd::std_specs::ops::AddAssignSpec>::add_assign_spec(
                    &a,
                    b,
                )).words() == add_words(a.words(), b.words()),
    ;
}

/// Lane-wise 64-bit wrapping addition: `+` on `u64x2` and `u64x2x4`.
pub trait ArithOps64: Add<Output = Self> + Sized + Copy + Clone + Words {
    proof fn lemma_arith_ops64()
        ensures
            <Self as vstd::std_specs::ops::AddSpec>::obeys_add_spec(),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::AddSpec>::add_req(a, b)]
                <Self as vstd::std_specs::ops::AddSpec>::add_req(a, b),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::AddSpec>::add_spec(a, b)]
                a.words().len() == b.words().len() ==> <Self as vstd::std_specs::ops::AddSpec>::add_spec(
                    a,
                    b,
                ).words() == add64_words(a.words(), b.words()),
    ;
}

/// Word-wise `^` and rotations.
pub trait BitOps32: BitXor<Output = Self> + RotateEachWord32 + Sized + Copy + Clone + Words {
    proof fn lemma_bit_ops32()
        ensures
            <Self as vstd::std_specs::ops::BitXorSpec>::obeys_bitxor_spec(),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::BitXorSpec>::bitxor_req(a, b)]
                <Self as vstd::std_specs::ops::BitXorSpec>::bitxor_req(a, b),
            forall|a: Self, b: Self|
                #![trigger <Self as vstd::std_specs::ops::BitXorSpec>::bitxor_spec(a, b)]
                a.words().len() == b.words().len() ==> <Self as vstd::std_specs::ops::BitXorSpec>::bitxor_spec(
                    a,
                    b,
                ).words() == xor_words(a.words(), b.words()),
    ;
}

/// `Into` conversions to a storage type that keep the words (the same bits).
pub trait IntoWords<S: Words>: Into<S> + Words {
    proof fn lemma_into_words()
        ensures
            <Self as vstd::std_specs::convert::IntoSpec<S>>::obeys_into_spec(),
            forall|v: Self|
                #![trigger <Self as vstd::std_specs::convert::IntoSpec<S>>::into_spec(v)]
                <Self as vstd::std_specs::convert::IntoSpec<S>>::into_spec(v).words() == v.words(),
    ;
}

/// The vector types of a machine and the constructors that `guts` uses (`ppv-lite86`'s
/// `Machine`, reduced to what is used).
pub trait Machine: Sized + Copy {
    type u32x4: Copy + Words + ArithOps + BitOps32 + LaneWords4 + Store<vec128_storage> + Vec4<
        u32,
    > + StoreBytes + MultiLane<[u32; 4]> + IntoWords<vec128_storage>;

    type u64x2: Copy + Words + ArithOps64 + Store<vec128_storage> + MultiLane<[u64; 2]> + IntoWords<
        vec128_storage,
    >;

    type u32x4x4: Copy + Words + ArithOps + BitOps32 + LaneWords4 + Store<vec512_storage> + Vec4Ext<
        Self::u32x4,
    > + Vector<[u32; 16]> + MultiLane<[Self::u32x4; 4]> + IntoWords<vec512_storage>;

    type u64x2x4: Copy + Words + ArithOps64 + MultiLane<[Self::u64x2; 4]> + IntoWords<
        vec512_storage,
    >;

    proof fn lemma_shapes()
        ensures
            forall|v: Self::u32x4| #[trigger] v.words().len() == 4,
            forall|v: Self::u64x2| #[trigger] v.words().len() == 4,
            forall|v: Self::u32x4x4| #[trigger] v.words().len() == 16,
            forall|v: Self::u64x2x4| #[trigger] v.words().len() == 16,
    ;

    #[inline(always)]
    fn unpack<S: Words, V: Store<S>>(self, s: S) -> (r: V)
        ensures
            r.words() == s.words(),
    {
        V::unpack(s)
    }

    #[inline(always)]
    fn vec<V, A: Lanes>(self, a: A) -> (r: V) where V: MultiLane<A>
        ensures
            r.words() == a.lanes_words(),
    {
        V::from_lanes(a)
    }

    #[inline(always)]
    fn read_le<V>(self, input: &[u8]) -> (r: V) where V: StoreBytes
        requires
            input@.len() == 16,
        ensures
            r.words() == le_words(input@),
    {
        V::read_le_bytes(input)
    }
}

/// All the facts about a machine's vector types, for proofs of code generic over `Machine`.
pub proof fn lemma_machine<M: Machine>()
    ensures
        forall|v: M::u32x4| #[trigger] v.words().len() == 4,
        forall|v: M::u64x2| #[trigger] v.words().len() == 4,
        forall|v: M::u32x4x4| #[trigger] v.words().len() == 16,
        forall|v: M::u64x2x4| #[trigger] v.words().len() == 16,
        <M::u32x4 as vstd::std_specs::ops::AddSpec>::obeys_add_spec(),
        <M::u32x4x4 as vstd::std_specs::ops::AddSpec>::obeys_add_spec(),
        <M::u64x2 as vstd::std_specs::ops::AddSpec>::obeys_add_spec(),
        <M::u64x2x4 as vstd::std_specs::ops::AddSpec>::obeys_add_spec(),
        <M::u32x4 as vstd::std_specs::convert::IntoSpec<vec128_storage>>::obeys_into_spec(),
        <M::u64x2 as vstd::std_specs::convert::IntoSpec<vec128_storage>>::obeys_into_spec(),
        <M::u32x4x4 as vstd::std_specs::convert::IntoSpec<vec512_storage>>::obeys_into_spec(),
        <M::u64x2x4 as vstd::std_specs::convert::IntoSpec<vec512_storage>>::obeys_into_spec(),
        forall|a: M::u32x4x4, b: M::u32x4x4|
            #![trigger <M::u32x4x4 as vstd::std_specs::ops::AddSpec>::add_req(a, b)]
            <M::u32x4x4 as vstd::std_specs::ops::AddSpec>::add_req(a, b),
        forall|a: M::u64x2, b: M::u64x2|
            #![trigger <M::u64x2 as vstd::std_specs::ops::AddSpec>::add_req(a, b)]
            <M::u64x2 as vstd::std_specs::ops::AddSpec>::add_req(a, b),
        forall|a: M::u64x2x4, b: M::u64x2x4|
            #![trigger <M::u64x2x4 as vstd::std_specs::ops::AddSpec>::add_req(a, b)]
            <M::u64x2x4 as vstd::std_specs::ops::AddSpec>::add_req(a, b),
        forall|a: M::u32x4x4, b: M::u32x4x4|
            #![trigger <M::u32x4x4 as vstd::std_specs::ops::AddSpec>::add_spec(a, b)]
            <M::u32x4x4 as vstd::std_specs::ops::AddSpec>::add_spec(a, b).words() == add_words(
                a.words(),
                b.words(),
            ),
        forall|a: M::u64x2, b: M::u64x2|
            #![trigger <M::u64x2 as vstd::std_specs::ops::AddSpec>::add_spec(a, b)]
            <M::u64x2 as vstd::std_specs::ops::AddSpec>::add_spec(a, b).words() == add64_words(
                a.words(),
                b.words(),
            ),
        forall|a: M::u64x2x4, b: M::u64x2x4|
            #![trigger <M::u64x2x4 as vstd::std_specs::ops::AddSpec>::add_spec(a, b)]
            <M::u64x2x4 as vstd::std_specs::ops::AddSpec>::add_spec(a, b).words() == add64_words(
                a.words(),
                b.words(),
            ),
        forall|v: M::u32x4|
            #![trigger <M::u32x4 as vstd::std_specs::convert::IntoSpec<vec128_storage>>::into_spec(v)]
            <M::u32x4 as vstd::std_specs::convert::IntoSpec<vec128_storage>>::into_spec(v).words()
                == v.words(),
        forall|v: M::u64x2|
            #![trigger <M::u64x2 as vstd::std_specs::convert::IntoSpec<vec128_storage>>::into_spec(v)]
            <M::u64x2 as vstd::std_specs::convert::IntoSpec<vec128_storage>>::into_spec(v).words()
                == v.words(),
        forall|v: M::u32x4x4|
            #![trigger <M::u32x4x4 as vstd::std_specs::convert::IntoSpec<vec512_storage>>::into_spec(v)]
            <M::u32x4x4 as vstd::std_specs::convert::IntoSpec<vec512_storage>>::into_spec(v).words()
                == v.words(),
        forall|v: M::u64x2x4|
            #![trigger <M::u64x2x4 as vstd::std_specs::convert::IntoSpec<vec512_storage>>::into_spec(v)]
            <M::u64x2x4 as vstd::std_specs::convert::IntoSpec<vec512_storage>>::into_spec(v).words()
                == v.words(),
{
    M::lemma_shapes();
    <M::u32x4 as ArithOps>::lemma_arith_ops();
    <M::u32x4x4 as ArithOps>::lemma_arith_ops();
    <M::u64x2 as ArithOps64>::lemma_arith_ops64();
    <M::u64x2x4 as ArithOps64>::lemma_arith_ops64();
    <M::u32x4 as IntoWords<vec128_storage>>::lemma_into_words();
    <M::u64x2 as IntoWords<vec128_storage>>::lemma_into_words();
    <M::u32x4x4 as IntoWords<vec512_storage>>::lemma_into_words();
    <M::u64x2x4 as IntoWords<vec512_storage>>::lemma_into_words();
}

// ----------------------------------------------------------------------------------- storage

/// Storage for a 128-bit vector (`ppv-lite86`: a `union` of `[u32; 4]`, `[u64; 2]`, `[u128; 1]`
/// and `__m128i`; comparing two of them compares all 128 bits, as here).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct vec128_storage {
    pub d: [u32; 4],
}

impl Words for vec128_storage {
    open spec fn words(self) -> Seq<u32> {
        self.d@
    }
}

impl From<[u32; 4]> for vec128_storage {
    #[inline(always)]
    fn from(u32x4: [u32; 4]) -> Self {
        vec128_storage { d: u32x4 }
    }
}

/// Storage for a 512-bit vector.
#[derive(Clone, Copy)]
pub struct vec512_storage {
    pub v128: [vec128_storage; 4],
}

impl Words for vec512_storage {
    open spec fn words(self) -> Seq<u32> {
        self.v128.lanes_words()
    }
}

// -------------------------------------------------------------------------------------- u32x4

#[derive(Clone, Copy)]
pub struct u32x4_generic(pub [u32; 4]);

impl Words for u32x4_generic {
    open spec fn words(self) -> Seq<u32> {
        self.0@
    }
}

pub open spec fn u32x4_add(a: u32x4_generic, b: u32x4_generic) -> u32x4_generic {
    u32x4_generic(
        [
            a.0[0].wrapping_add(b.0[0]),
            a.0[1].wrapping_add(b.0[1]),
            a.0[2].wrapping_add(b.0[2]),
            a.0[3].wrapping_add(b.0[3]),
        ],
    )
}

pub open spec fn u32x4_xor(a: u32x4_generic, b: u32x4_generic) -> u32x4_generic {
    u32x4_generic([a.0[0] ^ b.0[0], a.0[1] ^ b.0[1], a.0[2] ^ b.0[2], a.0[3] ^ b.0[3]])
}

impl Add for u32x4_generic {
    type Output = Self;

    #[inline(always)]
    fn add(self, rhs: Self) -> Self::Output {
        u32x4_generic(
            [
                self.0[0].wrapping_add(rhs.0[0]),
                self.0[1].wrapping_add(rhs.0[1]),
                self.0[2].wrapping_add(rhs.0[2]),
                self.0[3].wrapping_add(rhs.0[3]),
            ],
        )
    }
}

impl AddAssign for u32x4_generic {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs
    }
}

impl BitXor for u32x4_generic {
    type Output = Self;

    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self::Output {
        u32x4_generic(
            [self.0[0] ^ rhs.0[0], self.0[1] ^ rhs.0[1], self.0[2] ^ rhs.0[2], self.0[3] ^ rhs.0[3]],
        )
    }
}

impl RotateEachWord32 for u32x4_generic {
    #[inline(always)]
    fn rotate_each_word_right16(self) -> Self {
        let r = u32x4_generic(
            [
                self.0[0].rotate_right(16),
                self.0[1].rotate_right(16),
                self.0[2].rotate_right(16),
                self.0[3].rotate_right(16),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 16));
        r
    }

    #[inline(always)]
    fn rotate_each_word_right20(self) -> Self {
        let r = u32x4_generic(
            [
                self.0[0].rotate_right(20),
                self.0[1].rotate_right(20),
                self.0[2].rotate_right(20),
                self.0[3].rotate_right(20),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 20));
        r
    }

    #[inline(always)]
    fn rotate_each_word_right24(self) -> Self {
        let r = u32x4_generic(
            [
                self.0[0].rotate_right(24),
                self.0[1].rotate_right(24),
                self.0[2].rotate_right(24),
                self.0[3].rotate_right(24),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 24));
        r
    }

    #[inline(always)]
    fn rotate_each_word_right25(self) -> Self {
        let r = u32x4_generic(
            [
                self.0[0].rotate_right(25),
                self.0[1].rotate_right(25),
                self.0[2].rotate_right(25),
                self.0[3].rotate_right(25),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 25));
        r
    }
}

impl LaneWords4 for u32x4_generic {
    #[inline(always)]
    fn shuffle_lane_words1230(self) -> Self {
        let x = self.0;
        let r = Self([x[3], x[0], x[1], x[2]]);
        assert(r.words() =~= rot_lanes(self.words(), 3));
        r
    }

    #[inline(always)]
    fn shuffle_lane_words2301(self) -> Self {
        let x = self.0;
        let r = Self([x[2], x[3], x[0], x[1]]);
        assert(r.words() =~= rot_lanes(self.words(), 2));
        r
    }

    #[inline(always)]
    fn shuffle_lane_words3012(self) -> Self {
        let x = self.0;
        let r = Self([x[1], x[2], x[3], x[0]]);
        assert(r.words() =~= rot_lanes(self.words(), 1));
        r
    }
}

impl ArithOps for u32x4_generic {
    proof fn lemma_arith_ops() {
        assert forall|a: Self, b: Self| #[trigger]
            u32x4_add(a, b).words() =~= add_words(a.words(), b.words()) by {}
    }
}

impl BitOps32 for u32x4_generic {
    proof fn lemma_bit_ops32() {
        assert forall|a: Self, b: Self| #[trigger]
            u32x4_xor(a, b).words() =~= xor_words(a.words(), b.words()) by {}
    }
}

impl Store<vec128_storage> for u32x4_generic {
    #[inline(always)]
    fn unpack(s: vec128_storage) -> Self {
        Self(s.d)
    }
}

impl Vec4<u32> for u32x4_generic {
    #[inline(always)]
    fn extract(self, i: u32) -> u32 {
        self.0[i as usize]
    }

    #[inline(always)]
    fn insert(mut self, v: u32, i: u32) -> Self {
        self.0[i as usize] = v;
        self
    }
}

impl StoreBytes for u32x4_generic {
    #[inline(always)]
    fn read_le_bytes(input: &[u8]) -> Self {
        let r = Self(
            [
                (input[0] as u32) | ((input[1] as u32) << 8) | ((input[2] as u32) << 16) | ((
                input[3] as u32) << 24),
                (input[4] as u32) | ((input[5] as u32) << 8) | ((input[6] as u32) << 16) | ((
                input[7] as u32) << 24),
                (input[8] as u32) | ((input[9] as u32) << 8) | ((input[10] as u32) << 16) | ((
                input[11] as u32) << 24),
                (input[12] as u32) | ((input[13] as u32) << 8) | ((input[14] as u32) << 16) | ((
                input[15] as u32) << 24),
            ],
        );
        assert(r.words() =~= le_words(input@));
        r
    }

    #[inline(always)]
    fn write_le(self, out: &mut [u8]) {
        let x = self.0;
        out[0] = (x[0] & 0xff) as u8;
        out[1] = ((x[0] >> 8) & 0xff) as u8;
        out[2] = ((x[0] >> 16) & 0xff) as u8;
        out[3] = ((x[0] >> 24) & 0xff) as u8;
        out[4] = (x[1] & 0xff) as u8;
        out[5] = ((x[1] >> 8) & 0xff) as u8;
        out[6] = ((x[1] >> 16) & 0xff) as u8;
        out[7] = ((x[1] >> 24) & 0xff) as u8;
        out[8] = (x[2] & 0xff) as u8;
        out[9] = ((x[2] >> 8) & 0xff) as u8;
        out[10] = ((x[2] >> 16) & 0xff) as u8;
        out[11] = ((x[2] >> 24) & 0xff) as u8;
        out[12] = (x[3] & 0xff) as u8;
        out[13] = ((x[3] >> 8) & 0xff) as u8;
        out[14] = ((x[3] >> 16) & 0xff) as u8;
        out[15] = ((x[3] >> 24) & 0xff) as u8;
        assert(out@ =~= le_bytes(self.words()));
    }
}

impl MultiLane<[u32; 4]> for u32x4_generic {
    #[inline(always)]
    fn to_lanes(self) -> [u32; 4] {
        self.0
    }

    #[inline(always)]
    fn from_lanes(xs: [u32; 4]) -> Self {
        Self(xs)
    }
}

impl From<u32x4_generic> for vec128_storage {
    #[inline(always)]
    fn from(d: u32x4_generic) -> Self {
        Self { d: d.0 }
    }
}

impl IntoWords<vec128_storage> for u32x4_generic {
    proof fn lemma_into_words() {
    }
}

// -------------------------------------------------------------------------------------- u64x2

#[derive(Clone, Copy)]
pub struct u64x2_generic(pub [u64; 2]);

impl Words for u64x2_generic {
    open spec fn words(self) -> Seq<u32> {
        seq![lo(self.0[0]), hi(self.0[0]), lo(self.0[1]), hi(self.0[1])]
    }
}

pub open spec fn u64x2_add(a: u64x2_generic, b: u64x2_generic) -> u64x2_generic {
    u64x2_generic([a.0[0].wrapping_add(b.0[0]), a.0[1].wrapping_add(b.0[1])])
}

impl Add for u64x2_generic {
    type Output = Self;

    #[inline(always)]
    fn add(self, rhs: Self) -> Self::Output {
        u64x2_generic([self.0[0].wrapping_add(rhs.0[0]), self.0[1].wrapping_add(rhs.0[1])])
    }
}

impl ArithOps64 for u64x2_generic {
    proof fn lemma_arith_ops64() {
        assert forall|a: Self, b: Self| #[trigger]
            u64x2_add(a, b).words() =~= add64_words(a.words(), b.words()) by {
            lemma_join_split(a.0[0]);
            lemma_join_split(a.0[1]);
            lemma_join_split(b.0[0]);
            lemma_join_split(b.0[1]);
        }
    }
}

impl Store<vec128_storage> for u64x2_generic {
    /// The two little-endian 64-bit lanes of the storage.
    #[inline(always)]
    fn unpack(s: vec128_storage) -> Self {
        let r = Self(
            [
                (s.d[0] as u64) | ((s.d[1] as u64) << 32),
                (s.d[2] as u64) | ((s.d[3] as u64) << 32),
            ],
        );
        proof {
            lemma_split_join(s.d[0], s.d[1]);
            lemma_split_join(s.d[2], s.d[3]);
        }
        assert(r.words() =~= s.words());
        r
    }
}

impl MultiLane<[u64; 2]> for u64x2_generic {
    #[inline(always)]
    fn to_lanes(self) -> [u64; 2] {
        self.0
    }

    #[inline(always)]
    fn from_lanes(xs: [u64; 2]) -> Self {
        Self(xs)
    }
}

impl From<u64x2_generic> for vec128_storage {
    #[inline(always)]
    fn from(q: u64x2_generic) -> Self {
        Self { d: [q.0[0] as u32, (q.0[0] >> 32) as u32, q.0[1] as u32, (q.0[1] >> 32) as u32] }
    }
}

impl IntoWords<vec128_storage> for u64x2_generic {
    proof fn lemma_into_words() {
        assert forall|v: Self| #[trigger]
            <vec128_storage as vstd::std_specs::convert::FromSpec<u64x2_generic>>::from_spec(
                v,
            ).words() =~= v.words() by {}
    }
}

// ------------------------------------------------------------------------------------ u32x4x4

/// Four `u32x4` lanes (`ppv-lite86`: `x4<u32x4_generic>`).
#[derive(Clone, Copy)]
pub struct u32x4x4_generic(pub [u32x4_generic; 4]);

impl Words for u32x4x4_generic {
    open spec fn words(self) -> Seq<u32> {
        self.0.lanes_words()
    }
}

pub open spec fn u32x4x4_add(a: u32x4x4_generic, b: u32x4x4_generic) -> u32x4x4_generic {
    u32x4x4_generic(
        [
            u32x4_add(a.0[0], b.0[0]),
            u32x4_add(a.0[1], b.0[1]),
            u32x4_add(a.0[2], b.0[2]),
            u32x4_add(a.0[3], b.0[3]),
        ],
    )
}

pub open spec fn u32x4x4_xor(a: u32x4x4_generic, b: u32x4x4_generic) -> u32x4x4_generic {
    u32x4x4_generic(
        [
            u32x4_xor(a.0[0], b.0[0]),
            u32x4_xor(a.0[1], b.0[1]),
            u32x4_xor(a.0[2], b.0[2]),
            u32x4_xor(a.0[3], b.0[3]),
        ],
    )
}

impl Add for u32x4x4_generic {
    type Output = Self;

    #[inline(always)]
    fn add(self, rhs: Self) -> Self::Output {
        u32x4x4_generic(
            [
                self.0[0].add(rhs.0[0]),
                self.0[1].add(rhs.0[1]),
                self.0[2].add(rhs.0[2]),
                self.0[3].add(rhs.0[3]),
            ],
        )
    }
}

impl AddAssign for u32x4x4_generic {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs
    }
}

impl BitXor for u32x4x4_generic {
    type Output = Self;

    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self::Output {
        u32x4x4_generic(
            [
                self.0[0].bitxor(rhs.0[0]),
                self.0[1].bitxor(rhs.0[1]),
                self.0[2].bitxor(rhs.0[2]),
                self.0[3].bitxor(rhs.0[3]),
            ],
        )
    }
}

impl RotateEachWord32 for u32x4x4_generic {
    #[inline(always)]
    fn rotate_each_word_right16(self) -> Self {
        let r = u32x4x4_generic(
            [
                self.0[0].rotate_each_word_right16(),
                self.0[1].rotate_each_word_right16(),
                self.0[2].rotate_each_word_right16(),
                self.0[3].rotate_each_word_right16(),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 16));
        r
    }

    #[inline(always)]
    fn rotate_each_word_right20(self) -> Self {
        let r = u32x4x4_generic(
            [
                self.0[0].rotate_each_word_right20(),
                self.0[1].rotate_each_word_right20(),
                self.0[2].rotate_each_word_right20(),
                self.0[3].rotate_each_word_right20(),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 20));
        r
    }

    #[inline(always)]
    fn rotate_each_word_right24(self) -> Self {
        let r = u32x4x4_generic(
            [
                self.0[0].rotate_each_word_right24(),
                self.0[1].rotate_each_word_right24(),
                self.0[2].rotate_each_word_right24(),
                self.0[3].rotate_each_word_right24(),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 24));
        r
    }

    #[inline(always)]
    fn rotate_each_word_right25(self) -> Self {
        let r = u32x4x4_generic(
            [
                self.0[0].rotate_each_word_right25(),
                self.0[1].rotate_each_word_right25(),
                self.0[2].rotate_each_word_right25(),
                self.0[3].rotate_each_word_right25(),
            ],
        );
        assert(r.words() =~= rotr_words(self.words(), 25));
        r
    }
}

impl LaneWords4 for u32x4x4_generic {
    #[inline(always)]
    fn shuffle_lane_words1230(self) -> Self {
        let r = Self(
            [
                self.0[0].shuffle_lane_words1230(),
                self.0[1].shuffle_lane_words1230(),
                self.0[2].shuffle_lane_words1230(),
                self.0[3].shuffle_lane_words1230(),
            ],
        );
        assert(r.words() =~= rot_lanes(self.words(), 3));
        r
    }

    // (In its own solver: with the specification of `==` on `vec128_storage` in `guts.rs`, the
    // shared solver of this module exceeds the resource limit here; alone, it needs the same as
    // before.)
    #[inline(always)]
    #[verifier::spinoff_prover]
    fn shuffle_lane_words2301(self) -> Self {
        let r = Self(
            [
                self.0[0].shuffle_lane_words2301(),
                self.0[1].shuffle_lane_words2301(),
                self.0[2].shuffle_lane_words2301(),
                self.0[3].shuffle_lane_words2301(),
            ],
        );
        assert(r.words() =~= rot_lanes(self.words(), 2));
        r
    }

    #[inline(always)]
    fn shuffle_lane_words3012(self) -> Self {
        let r = Self(
            [
                self.0[0].shuffle_lane_words3012(),
                self.0[1].shuffle_lane_words3012(),
                self.0[2].shuffle_lane_words3012(),
                self.0[3].shuffle_lane_words3012(),
            ],
        );
        assert(r.words() =~= rot_lanes(self.words(), 1));
        r
    }
}

impl ArithOps for u32x4x4_generic {
    proof fn lemma_arith_ops() {
        assert forall|a: Self, b: Self| #[trigger]
            u32x4x4_add(a, b).words() =~= add_words(a.words(), b.words()) by {}
    }
}

impl BitOps32 for u32x4x4_generic {
    proof fn lemma_bit_ops32() {
        assert forall|a: Self, b: Self| #[trigger]
            u32x4x4_xor(a, b).words() =~= xor_words(a.words(), b.words()) by {}
    }
}

impl Store<vec512_storage> for u32x4x4_generic {
    #[inline(always)]
    fn unpack(p: vec512_storage) -> Self {
        Self(
            [
                u32x4_generic::unpack(p.v128[0]),
                u32x4_generic::unpack(p.v128[1]),
                u32x4_generic::unpack(p.v128[2]),
                u32x4_generic::unpack(p.v128[3]),
            ],
        )
    }
}

impl Vec4Ext<u32x4_generic> for u32x4x4_generic {
    #[inline(always)]
    fn transpose4(a: Self, b: Self, c: Self, d: Self) -> (Self, Self, Self, Self) {
        let r = (
            u32x4x4_generic([a.0[0], b.0[0], c.0[0], d.0[0]]),
            u32x4x4_generic([a.0[1], b.0[1], c.0[1], d.0[1]]),
            u32x4x4_generic([a.0[2], b.0[2], c.0[2], d.0[2]]),
            u32x4x4_generic([a.0[3], b.0[3], c.0[3], d.0[3]]),
        );
        assert forall|x: Self, l: int| 0 <= l < 4 implies #[trigger] lane(x.words(), l)
            =~= x.0[l].words() by {}
        r
    }
}

impl Vector<[u32; 16]> for u32x4x4_generic {
    fn to_scalars(self) -> [u32; 16] {
        let [a, b, c, d] = self.0;
        let a = a.0;
        let b = b.0;
        let c = c.0;
        let d = d.0;
        let r = [
            a[0], a[1], a[2], a[3],  //
            b[0], b[1], b[2], b[3],  //
            c[0], c[1], c[2], c[3],  //
            d[0], d[1], d[2], d[3],  //
        ];
        assert(r@ =~= self.words());
        r
    }
}

impl MultiLane<[u32x4_generic; 4]> for u32x4x4_generic {
    #[inline(always)]
    fn to_lanes(self) -> [u32x4_generic; 4] {
        self.0
    }

    #[inline(always)]
    fn from_lanes(lanes: [u32x4_generic; 4]) -> Self {
        Self(lanes)
    }
}

impl From<u32x4x4_generic> for vec512_storage {
    #[inline(always)]
    fn from(x: u32x4x4_generic) -> Self {
        vec512_storage { v128: [x.0[0].into(), x.0[1].into(), x.0[2].into(), x.0[3].into()] }
    }
}

impl IntoWords<vec512_storage> for u32x4x4_generic {
    proof fn lemma_into_words() {
    }
}

// ------------------------------------------------------------------------------------ u64x2x4

/// Four `u64x2` lanes (`ppv-lite86`: `x4<u64x2_generic>`).
#[derive(Clone, Copy)]
pub struct u64x2x4_generic(pub [u64x2_generic; 4]);

impl Words for u64x2x4_generic {
    open spec fn words(self) -> Seq<u32> {
        self.0.lanes_words()
    }
}

pub open spec fn u64x2x4_add(a: u64x2x4_generic, b: u64x2x4_generic) -> u64x2x4_generic {
    u64x2x4_generic(
        [
            u64x2_add(a.0[0], b.0[0]),
            u64x2_add(a.0[1], b.0[1]),
            u64x2_add(a.0[2], b.0[2]),
            u64x2_add(a.0[3], b.0[3]),
        ],
    )
}

impl Add for u64x2x4_generic {
    type Output = Self;

    #[inline(always)]
    fn add(self, rhs: Self) -> Self::Output {
        u64x2x4_generic(
            [
                self.0[0].add(rhs.0[0]),
                self.0[1].add(rhs.0[1]),
                self.0[2].add(rhs.0[2]),
                self.0[3].add(rhs.0[3]),
            ],
        )
    }
}

impl ArithOps64 for u64x2x4_generic {
    proof fn lemma_arith_ops64() {
        assert forall|a: Self, b: Self| #[trigger]
            u64x2x4_add(a, b).words() =~= add64_words(a.words(), b.words()) by {
            lemma_join_split(a.0[0].0[0]);
            lemma_join_split(a.0[0].0[1]);
            lemma_join_split(a.0[1].0[0]);
            lemma_join_split(a.0[1].0[1]);
            lemma_join_split(a.0[2].0[0]);
            lemma_join_split(a.0[2].0[1]);
            lemma_join_split(a.0[3].0[0]);
            lemma_join_split(a.0[3].0[1]);
            lemma_join_split(b.0[0].0[0]);
            lemma_join_split(b.0[0].0[1]);
            lemma_join_split(b.0[1].0[0]);
            lemma_join_split(b.0[1].0[1]);
            lemma_join_split(b.0[2].0[0]);
            lemma_join_split(b.0[2].0[1]);
            lemma_join_split(b.0[3].0[0]);
            lemma_join_split(b.0[3].0[1]);
        }
    }
}

impl MultiLane<[u64x2_generic; 4]> for u64x2x4_generic {
    #[inline(always)]
    fn to_lanes(self) -> [u64x2_generic; 4] {
        self.0
    }

    #[inline(always)]
    fn from_lanes(lanes: [u64x2_generic; 4]) -> Self {
        Self(lanes)
    }
}

impl From<u64x2x4_generic> for vec512_storage {
    #[inline(always)]
    fn from(x: u64x2x4_generic) -> Self {
        vec512_storage { v128: [x.0[0].into(), x.0[1].into(), x.0[2].into(), x.0[3].into()] }
    }
}

impl IntoWords<vec512_storage> for u64x2x4_generic {
    proof fn lemma_into_words() {
        assert forall|v: Self| #[trigger]
            <vec512_storage as vstd::std_specs::convert::FromSpec<u64x2x4_generic>>::from_spec(
                v,
            ).words() =~= v.words() by {
            let s = <vec512_storage as vstd::std_specs::convert::FromSpec<
                u64x2x4_generic,
            >>::from_spec(v);
            assert(s.v128[0].words() =~= v.0[0].words());
            assert(s.v128[1].words() =~= v.0[1].words());
            assert(s.v128[2].words() =~= v.0[2].words());
            assert(s.v128[3].words() =~= v.0[3].words());
        }
    }
}

// ------------------------------------------------------------------------------------ machine

/// The portable machine (`ppv-lite86`: `GenericMachine`).
#[derive(Clone, Copy)]
pub struct GenericMachine;

impl Machine for GenericMachine {
    type u32x4 = u32x4_generic;
    type u64x2 = u64x2_generic;
    type u32x4x4 = u32x4x4_generic;
    type u64x2x4 = u64x2x4_generic;

    proof fn lemma_shapes() {
    }
}

// ------------------------------------------------- specifications of the operators and `From`

/// The specifications that `vstd` attaches to `+`, `+=`, `^` and `From` for the types above.
/// They contain only specification functions, which do not exist in a normal build; hence the
/// `cfg`, which leaves the compiled program unchanged.
#[cfg(verus_keep_ghost)]
mod operator_specs {
    use super::*;
    use vstd::std_specs::convert::FromSpecImpl;
    use vstd::std_specs::ops::{AddAssignSpecImpl, AddSpecImpl, BitXorSpecImpl};

    impl AddSpecImpl for u32x4_generic {
        open spec fn obeys_add_spec() -> bool {
            true
        }

        open spec fn add_req(self, rhs: Self) -> bool {
            true
        }

        open spec fn add_spec(self, rhs: Self) -> Self {
            u32x4_add(self, rhs)
        }
    }

    impl AddAssignSpecImpl for u32x4_generic {
        open spec fn obeys_add_assign_spec() -> bool {
            true
        }

        open spec fn add_assign_req(&self, rhs: Self) -> bool {
            true
        }

        open spec fn add_assign_spec(&self, rhs: Self) -> &Self {
            &u32x4_add(*self, rhs)
        }
    }

    impl BitXorSpecImpl for u32x4_generic {
        open spec fn obeys_bitxor_spec() -> bool {
            true
        }

        open spec fn bitxor_req(self, rhs: Self) -> bool {
            true
        }

        open spec fn bitxor_spec(self, rhs: Self) -> Self {
            u32x4_xor(self, rhs)
        }
    }

    impl AddSpecImpl for u64x2_generic {
        open spec fn obeys_add_spec() -> bool {
            true
        }

        open spec fn add_req(self, rhs: Self) -> bool {
            true
        }

        open spec fn add_spec(self, rhs: Self) -> Self {
            u64x2_add(self, rhs)
        }
    }

    impl AddSpecImpl for u32x4x4_generic {
        open spec fn obeys_add_spec() -> bool {
            true
        }

        open spec fn add_req(self, rhs: Self) -> bool {
            true
        }

        open spec fn add_spec(self, rhs: Self) -> Self {
            u32x4x4_add(self, rhs)
        }
    }

    impl AddAssignSpecImpl for u32x4x4_generic {
        open spec fn obeys_add_assign_spec() -> bool {
            true
        }

        open spec fn add_assign_req(&self, rhs: Self) -> bool {
            true
        }

        open spec fn add_assign_spec(&self, rhs: Self) -> &Self {
            &u32x4x4_add(*self, rhs)
        }
    }

    impl BitXorSpecImpl for u32x4x4_generic {
        open spec fn obeys_bitxor_spec() -> bool {
            true
        }

        open spec fn bitxor_req(self, rhs: Self) -> bool {
            true
        }

        open spec fn bitxor_spec(self, rhs: Self) -> Self {
            u32x4x4_xor(self, rhs)
        }
    }

    impl AddSpecImpl for u64x2x4_generic {
        open spec fn obeys_add_spec() -> bool {
            true
        }

        open spec fn add_req(self, rhs: Self) -> bool {
            true
        }

        open spec fn add_spec(self, rhs: Self) -> Self {
            u64x2x4_add(self, rhs)
        }
    }

    impl FromSpecImpl<[u32; 4]> for vec128_storage {
        open spec fn obeys_from_spec() -> bool {
            true
        }

        open spec fn from_spec(v: [u32; 4]) -> Self {
            vec128_storage { d: v }
        }
    }

    impl FromSpecImpl<u32x4_generic> for vec128_storage {
        open spec fn obeys_from_spec() -> bool {
            true
        }

        open spec fn from_spec(v: u32x4_generic) -> Self {
            vec128_storage { d: v.0 }
        }
    }

    impl FromSpecImpl<u64x2_generic> for vec128_storage {
        open spec fn obeys_from_spec() -> bool {
            true
        }

        open spec fn from_spec(v: u64x2_generic) -> Self {
            vec128_storage { d: [lo(v.0[0]), hi(v.0[0]), lo(v.0[1]), hi(v.0[1])] }
        }
    }

    impl FromSpecImpl<u32x4x4_generic> for vec512_storage {
        open spec fn obeys_from_spec() -> bool {
            true
        }

        open spec fn from_spec(x: u32x4x4_generic) -> Self {
            vec512_storage {
                v128: [
                    vec128_storage { d: x.0[0].0 },
                    vec128_storage { d: x.0[1].0 },
                    vec128_storage { d: x.0[2].0 },
                    vec128_storage { d: x.0[3].0 },
                ],
            }
        }
    }

    impl FromSpecImpl<u64x2x4_generic> for vec512_storage {
        open spec fn obeys_from_spec() -> bool {
            true
        }

        open spec fn from_spec(x: u64x2x4_generic) -> Self {
            vec512_storage {
                v128: [
                    vec128_storage { d: [lo(x.0[0].0[0]), hi(x.0[0].0[0]), lo(x.0[0].0[1]), hi(x.0[0].0[1])] },
                    vec128_storage { d: [lo(x.0[1].0[0]), hi(x.0[1].0[0]), lo(x.0[1].0[1]), hi(x.0[1].0[1])] },
                    vec128_storage { d: [lo(x.0[2].0[0]), hi(x.0[2].0[0]), lo(x.0[2].0[1]), hi(x.0[2].0[1])] },
                    vec128_storage { d: [lo(x.0[3].0[0]), hi(x.0[3].0[0]), lo(x.0[3].0[1]), hi(x.0[3].0[1])] },
                ],
            }
        }
    }
}

} // verus!
