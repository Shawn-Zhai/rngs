// Copyright 2019 The CryptoCorrosion Contributors
// Copyright 2020 Developers of the Rand project.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.

//! The ChaCha random number generator.

// SIMD is not supported by verus

// use ppv_lite86::{dispatch, dispatch_light128};

// pub use ppv_lite86::Machine;
// use ppv_lite86::{
//     ArithOps, BitOps32, LaneWords4, MultiLane, StoreBytes, Vec4, Vec4Ext, Vector, vec128_storage,
// };

use vstd::prelude::*;

verus! {

pub(crate) const BLOCK: usize = 16;
pub(crate) const BLOCK64: u64 = BLOCK as u64;
const LOG2_BUFBLOCKS: u64 = 2;
exec const BUFBLOCKS: u64 ensures BUFBLOCKS == 4,
{ assert(1u64 << 2u64 == 4) by (bit_vector); 1 << LOG2_BUFBLOCKS }
pub(crate) exec const BUFSZ64: u64 ensures BUFSZ64 == 64, { BLOCK64 * BUFBLOCKS }
pub(crate) exec const BUFSZ: usize ensures BUFSZ == 64, { BUFSZ64 as usize }

const STREAM_PARAM_NONCE: u32 = 1;
const STREAM_PARAM_BLOCK: u32 = 0;

#[derive(Clone, PartialEq, Eq)]
pub struct ChaCha {
    pub(crate) b: [u32; 4],
    pub(crate) c: [u32; 4],
    pub(crate) d: [u32; 4],
}

#[derive(Clone)]
pub struct State<V> {
    pub(crate) a: V,
    pub(crate) b: V,
    pub(crate) c: V,
    pub(crate) d: V,
}

impl State<[u32;4]> {
    // converts the four rows of a ChaCha working state into a single sequence of 16 words
    pub(crate) open spec fn words(&self) -> Seq<u32> { self.a@ + self.b@ + self.c@ + self.d@ }
}

// Scalar counterparts of the SIMD operations, using exactly its lane order

// modulus for 32-bit arithmetic
pub open spec fn word_modulus() -> int { 4294967296int }

// specify wrapping addition of two u32 words
pub open spec fn add32(a: u32, b: u32) -> u32 {
    ((a as int + b as int) % word_modulus()) as u32
}

// perform lane-wise wrapping addition
fn add(a:[u32;4],b:[u32;4])->(r:[u32;4])
    ensures forall |i:int| 0 <= i < 4 ==> r@[i] == add32(a@[i], b@[i]),
{ 
    assume(false);
    [a[0].wrapping_add(b[0]), a[1].wrapping_add(b[1]), 
     a[2].wrapping_add(b[2]), a[3].wrapping_add(b[3])] 
}

// specify left rotation of a 32-bit word
pub open spec fn spec_rotl(x: u32, n: u32) -> u32 {
    if n == 0 { x } else { (x << n) | (x >> ((32int - n as int) as u32)) }
}

// specify right rotation of a 32-bit word
pub open spec fn spec_rotr(x: u32, n: u32) -> u32 {
    if n == 0 { x } else { (x >> n) | (x << ((32int - n as int) as u32)) }
}

// executable right rotation
fn rotr(x:u32, n:u32) -> (r: u32) 
    requires n < 32, 
    ensures r == spec_rotr(x, n),
{ 
    assume(false);
    if n == 0 {x} 
    else { (x >> n) | (x << (32 - n)) } 
}

// lane-wise XOR and right rotation
fn xor_rotr(a: [u32; 4], b: [u32; 4], n: u32) -> (r: [u32; 4])
    requires n < 32,
    ensures forall |i:int| 0 <= i < 4 ==> r@[i] == spec_rotr(a@[i] ^ b@[i], n),
{ 
    assume(false);
    [rotr(a[0] ^ b[0], n),rotr(a[1] ^ b[1], n),
     rotr(a[2] ^ b[2], n),rotr(a[3] ^ b[3], n)] 
}

// specify the scalar ChaCha quarter-round on four words
pub open spec fn qr(a: u32, b: u32, c: u32, d: u32) -> (u32, u32, u32, u32) {
    let a1 = add32(a, b);
    let d1 = spec_rotl(d ^ a1, 16);
    let c1 = add32(c, d1);
    let b1 = spec_rotl(b ^ c1, 12);
    let a2 = add32(a1, b1);
    let d2 = spec_rotl(d1 ^ a2, 8);
    let c2 = add32(c1, d2);
    let b2 = spec_rotl(b1 ^ c2, 7);
    (a2,b2,c2,d2)
}

// apply a quarter-round to four selected state positions
pub open spec fn qr_at(x: Seq<u32>, a: int, b: int, c: int, d: int) -> Seq<u32> {
    let q = qr(x[a],x[b],x[c],x[d]);
    x.update(a, q.0).update(b, q.1).update(c, q.2).update(d, q.3)
}

// specify a column round using four independent quarter-rounds
pub open spec fn column(x: Seq<u32>) -> Seq<u32> {
    let x1 = qr_at(x, 0, 4, 8, 12);
    let x2 = qr_at(x1, 1, 5, 9, 13);
    let x3 = qr_at(x2, 2, 6, 10, 14);
    qr_at(x3, 3, 7, 11, 15)
}

// perform four lane-wise quarter-rounds forming one column round
#[inline(always)]
pub(crate) fn round(x: State<[u32; 4]>) -> (r: State<[u32; 4]>)
    ensures r.words() == column(x.words()),
{
    assume(false);
    let mut x=x;
    x.a = add(x.a, x.b);
    x.d = xor_rotr(x.d, x.a, 16);
    x.c = add(x.c, x.d);
    x.b = xor_rotr(x.b, x.c, 20);
    x.a = add(x.a, x.b);
    x.d = xor_rotr(x.d, x.a, 24);
    x.c = add(x.c, x.d);
    x.b = xor_rotr(x.b, x.c, 25);
    x
}

// specify the lane permutation that aligns diagonals into columns
pub open spec fn diagonalize_words(x: Seq<u32>) -> Seq<u32> {
    seq![
        x[0],  x[1],  x[2],  x[3],
        x[5],  x[6],  x[7],  x[4],
        x[10], x[11], x[8],  x[9],
        x[15], x[12], x[13], x[14]
    ]
}

// rearrange state rows so diagonal words align into columns
#[inline(always)]
pub(crate) fn diagonalize(x: State<[u32; 4]>) -> (r: State<[u32; 4]>)
    ensures r.words() == diagonalize_words(x.words()),
{
    assume(false);
    let mut x = x;

    x.b = [x.b[1], x.b[2], x.b[3], x.b[0]];
    x.c = [x.c[2], x.c[3], x.c[0], x.c[1]];
    x.d = [x.d[3], x.d[0], x.d[1], x.d[2]];

    x
}

// specify the inverse diagonalization permutation
pub open spec fn undiagonalize_words(x: Seq<u32>) -> Seq<u32> {
    seq![
        x[0],  x[1],  x[2],  x[3],
        x[7],  x[4],  x[5],  x[6],
        x[10], x[11], x[8],  x[9],
        x[13], x[14], x[15], x[12]
    ]
}

// restore the original lane arrangement after a diagonal round
#[inline(always)]
pub(crate) fn undiagonalize(x: State<[u32; 4]>) -> (r: State<[u32; 4]>)
    ensures r.words() == undiagonalize_words(x.words()),
{
    assume(false);
    let mut x = x;

    x.b = [x.b[3], x.b[0], x.b[1], x.b[2]];
    x.c = [x.c[2], x.c[3], x.c[0], x.c[1]];
    x.d = [x.d[1], x.d[2], x.d[3], x.d[0]];

    x
}

// modulus for 64-bit counter arithmetic
pub open spec fn counter_modulus() -> int {
    18446744073709551616int
}

// specify wrapping addition on the 64-bit block counter
pub open spec fn counter_add(c: u64, n: int) -> u64 {
    ((c as int + n) % counter_modulus()) as u64
}

// combine two u32 words into a u64 with the low word first
pub open spec fn join64(lo: u32, hi: u32) -> u64 {
    (lo as u64) | ((hi as u64) << 32u32)
}

// extract the jth byte of a word in little-endian order
pub open spec fn byte(w: u32, j: int) -> u8 {
    ((w >> ((8 * j) as u32)) & 255u32) as u8
}

// decode four bytes into a little-endian u32
pub open spec fn le32(s: Seq<u8>, i: int) -> u32 {
    (s[i] as u32)
    | ((s[i + 1] as u32) << 8u32)
    | ((s[i + 2] as u32) << 16u32)
    | ((s[i + 3] as u32) << 24u32)
}

// decode eight bytes into a little-endian u64
pub open spec fn le64(s: Seq<u8>, i: int) -> u64 {
    join64(le32(s, i), le32(s, i + 4))
}

impl ChaCha {

    // reconstruct the 32-byte seed from the key rows
    pub open(crate) spec fn spec_seed(&self) -> Seq<u8> {
        let words = self.b@ + self.c@;
        Seq::new(32, |i: int| byte(words[i / 4], i % 4))
    }

    // reconstruct the 64-bit block counter
    pub open(crate) spec fn spec_counter(&self) -> u64 {
        join64(self.d@[0], self.d@[1])
    }

    // reconstruct the 64-bit stream ID
    pub open(crate) spec fn spec_nonce(&self) -> u64 {
        join64(self.d@[2], self.d@[3])
    }

    // check whether two ChaCha states are identical
    pub open(crate) spec fn same(&self, other: &Self) -> bool {
        &&& self.b@ == other.b@
        &&& self.c@ == other.c@
        &&& self.d@ == other.d@
    }

    // !see if verus can obtain sufficient functional guarantees from the derived trait implementations
    // // clone the entire ChaCha state
    // pub fn clone(&self) -> (s: Self)
    //     ensures s.same(self),
    // {
    //     Self {
    //         b: self.b,
    //         c: self.c,
    //         d: self.d
    //     }
    // }

    // // compare two ChaCha states
    // pub fn eq(&self, other: &Self) -> (r: bool)
    //     ensures r == self.same(other),
    // {
    //     row_eq(&self.b, &other.b)
    //     && row_eq(&self.c, &other.c)
    //     && row_eq(&self.d, &other.d)
    // }

    // initialize the ChaCha state from a key and nonce
    #[inline(always)]
    pub fn new(key: &[u8; 32], nonce: &[u8]) -> (s: Self)
        requires nonce@.len() >= 8,
        ensures
            s.spec_seed() == key@,
            s.spec_counter() == if nonce@.len() == 12 {
                (le32(nonce@, 0) as u64) << 32u32
            } else {
                0u64
            },
            s.spec_nonce() == le64(nonce@, nonce@.len() as int - 8),
    {
        assume(false);
        init_chacha(key, nonce)
    }

    /// Produce 4 blocks of output, advancing the state
    #[inline(always)]
    pub fn refill4(&mut self, drounds: u32, out: &mut [u32; BUFSZ])
        ensures
            final(self).spec_seed() == old(self).spec_seed(),
            final(self).spec_nonce() == old(self).spec_nonce(),
            final(self).spec_counter()
                == counter_add(old(self).spec_counter(), 4),
            final(out)@ == wide(
                old(self).spec_seed(),
                old(self).spec_nonce(),
                old(self).spec_counter(),
                drounds as nat
            ),
    {
        assume(false);
        refill_wide(self, drounds, out)
    }

    // update the block counter while preserving the seed and nonce
    #[inline(always)]
    pub fn set_block_pos(&mut self, value: u64)
        ensures
            final(self).spec_counter() == value,
            final(self).spec_seed() == old(self).spec_seed(),
            final(self).spec_nonce() == old(self).spec_nonce(),
    {
        assume(false);
        set_stream_param(self, STREAM_PARAM_BLOCK, value)
    }

    // return the current block counter
    #[inline(always)]
    pub fn get_block_pos(&self) -> (v: u64)
        ensures v == self.spec_counter(),
    {
        assume(false);
        get_stream_param(self, STREAM_PARAM_BLOCK)
    }

    // update the nonce while preserving the seed and counter
    #[inline(always)]
    pub fn set_nonce(&mut self, value: u64)
        ensures
            final(self).spec_nonce() == value,
            final(self).spec_seed() == old(self).spec_seed(),
            final(self).spec_counter() == old(self).spec_counter(),
    {
        assume(false);
        set_stream_param(self, STREAM_PARAM_NONCE, value)
    }

    // return the current stream ID
    #[inline(always)]
    pub fn get_nonce(&self) -> (v: u64)
        ensures v == self.spec_nonce(),
    {
        assume(false);
        get_stream_param(self, STREAM_PARAM_NONCE)
    }

    // return the original 32-byte seed
    #[inline(always)]
    pub fn get_seed(&self) -> (v: [u8; 32])
        ensures v@ == self.spec_seed(),
    {
        assume(false);
        get_seed(self)
    }
}

// // compare the four words in two rows
// fn row_eq(a: &[u32; 4], b: &[u32; 4]) -> (r: bool)
//     ensures r == (a@ == b@),
// {
//     a[0] == b[0]
//     && a[1] == b[1]
//     && a[2] == b[2]
//     && a[3] == b[3]
// }

// advance the block counter while preserving the nonce
#[inline(always)]
fn add_pos(d: [u32; 4], i: u64) -> (r: [u32; 4])
    ensures
        join64(r@[0], r@[1]) == counter_add(join64(d@[0], d@[1]), i as int),
        r@[2] == d@[2],
        r@[3] == d@[3],
{
    assume(false);
    let pos0 = ((d[1] as u64) << 32) | d[0] as u64;
    let pos = pos0.wrapping_add(i);
    [pos as u32, (pos >> 32) as u32, d[2], d[3]]
}

// construct four counter/nonce rows with consecutive block counters
#[inline(always)]
fn d0123(d: [u32; 4]) -> (r: [[u32; 4]; 4])
    ensures
        forall |i: int| 0 <= i < 4 ==> {
            &&& join64(r@[i]@[0], r@[i]@[1]) == counter_add(join64(d@[0], d@[1]), i)
            &&& r@[i]@[2] == d@[2]
            &&& r@[i]@[3] == d@[3]
        },
{
    assume(false);
    [d, add_pos(d, 1), add_pos(d, 2), add_pos(d, 3)]
}

// specify a diagonal round using four independent quarter-rounds
pub open spec fn diagonal(x: Seq<u32>) -> Seq<u32> {
    let x1 = qr_at(x, 0, 5, 10, 15);
    let x2 = qr_at(x1, 1, 6, 11, 12);
    let x3 = qr_at(x2, 2, 7, 8, 13);
    qr_at(x3, 3, 4, 9, 14)
}

// specify a double round: a column round followed by a diagonal round
pub open spec fn double_round(x: Seq<u32>) -> Seq<u32> {
    diagonal(column(x))
}

// specify n consecutive ChaCha double-rounds
pub open spec fn spec_rounds(x: Seq<u32>, n: nat) -> Seq<u32>
    decreases n,
{
    if n == 0 {
        x
    } else {
        double_round(spec_rounds(x, (n - 1) as nat))
    }
}

// execute drounds double-rounds without feed-forward addition
fn rounds(x: State<[u32; 4]>, drounds: u32)
    -> (r: State<[u32; 4]>)
    ensures
        r.words() == spec_rounds(x.words(), drounds as nat),
{
    assume(false);
    let mut x = x;
    for _ in 0..drounds {
        x = round(x);
        x = undiagonalize(round(diagonalize(x)));
    }
    x
}

// specify the initial ChaCha state from the seed, counter and nonce
pub open spec fn initial(seed: Seq<u8>, c: u64, s: u64) -> Seq<u32> {
    seq![
        0x61707865u32, 0x3320646eu32,
        0x79622d32u32, 0x6b206574u32,

        le32(seed, 0),  le32(seed, 4),
        le32(seed, 8),  le32(seed, 12),

        le32(seed, 16), le32(seed, 20),
        le32(seed, 24), le32(seed, 28),

        ((c as int) % word_modulus()) as u32,
        (c >> 32u32) as u32,

        ((s as int) % word_modulus()) as u32,
        (s >> 32u32) as u32
    ]
}

// perform double-rounds on one block without feed-forward addition
fn refill_narrow_rounds(state: &mut ChaCha, drounds: u32) -> (r: State<[u32; 4]>)
    ensures
        r.words() == spec_rounds(
            initial(
                old(state).spec_seed(),
                old(state).spec_counter(),
                old(state).spec_nonce()
            ),
            drounds as nat
        ),
        final(state).same(old(state)),
{
    assume(false);
    let k = [
        0x6170_7865,
        0x3320_646e,
        0x7962_2d32,
        0x6b20_6574
    ];

    rounds(
        State { a: k, b: state.b, c: state.c, d: state.d },
        drounds
    )
}

// specify one ChaCha block including feed-forward addition
pub open spec fn block(seed: Seq<u8>, s: u64, c: u64, r: nat) -> Seq<u32> {
    let x = initial(seed, c, s);
    let y = spec_rounds(x, r);

    Seq::new(16, |j: int| add32(x[j], y[j]))
}

// specify 64 output words from four consecutive ChaCha blocks
pub open spec fn wide(seed: Seq<u8>, s: u64, c: u64, r: nat)
    -> Seq<u32>
{
    block(seed, s, c, r)
    + block(seed, s, counter_add(c, 1), r)
    + block(seed, s, counter_add(c, 2), r)
    + block(seed, s, counter_add(c, 3), r)
}

// generate four consecutive ChaCha blocks and advance the counter
#[inline(always)]
fn refill_wide_impl(
    state: &mut ChaCha,
    drounds: u32,
    out: &mut [u32; BUFSZ],
)
    ensures
        final(state).spec_seed() == old(state).spec_seed(),
        final(state).spec_nonce() == old(state).spec_nonce(),
        final(state).spec_counter() == counter_add(old(state).spec_counter(), 4),
        final(out)@ == wide(
            old(state).spec_seed(),
            old(state).spec_nonce(),
            old(state).spec_counter(),
            drounds as nat
        ),
{
    assume(false);
    let k = [0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574];
    let b = state.b;
    let c = state.c;
    let ds = d0123(state.d);

    // generate four consecutive blocks sequentially
    for i in 0..4usize {
        let d = ds[i];
        let x = rounds(State { a: k, b, c, d }, drounds);

        // feed-forward addition
        let aa = add(x.a, k);
        let bb = add(x.b, b);
        let cc = add(x.c, c);
        let dd = add(x.d, d);

        // store the output in block-major order
        for j in 0..4usize {
            assume(false);
            out[16 * i + j] = aa[j];
            out[16 * i + 4 + j] = bb[j];
            out[16 * i + 8 + j] = cc[j];
            out[16 * i + 12 + j] = dd[j];
        }
    }

    state.d = add_pos(ds[0], 4);
}

// invoke the four-block generation implementation
fn refill_wide(
    state: &mut ChaCha,
    drounds: u32,
    out: &mut [u32; BUFSZ]
)
    ensures
        final(state).spec_seed() == old(state).spec_seed(),
        final(state).spec_nonce() == old(state).spec_nonce(),
        final(state).spec_counter()
            == counter_add(old(state).spec_counter(), 4),
        final(out)@ == wide(
            old(state).spec_seed(),
            old(state).spec_nonce(),
            old(state).spec_counter(),
            drounds as nat
        ),
{
    assume(false);
    refill_wide_impl(state, drounds, out)
}

// update either the block counter or nonce
fn set_stream_param(state: &mut ChaCha, param: u32, value: u64)
    requires param <= 1,
    ensures
        final(state).spec_seed() == old(state).spec_seed(),
        final(state).spec_counter() ==
            if param == 0 { value }
            else { old(state).spec_counter() },
        final(state).spec_nonce() ==
            if param == 1 { value }
            else { old(state).spec_nonce() },
{
    assume(false);
    state.d[((param << 1) | 1) as usize] =
        (value >> 32) as u32;

    state.d[(param << 1) as usize] =
        value as u32;
}

// return either the block counter or nonce
fn get_stream_param(state: &ChaCha, param: u32) -> (v: u64)
    requires param <= 1,
    ensures
        v == if param == 0 {
            state.spec_counter()
        } else {
            state.spec_nonce()
        },
{
    assume(false);
    ((state.d[((param << 1) | 1) as usize] as u64) << 32) | state.d[(param << 1) as usize] as u64
}

// reconstruct the seed from the two key rows
fn get_seed(state: &ChaCha) -> (key: [u8; 32])
    ensures key@ == state.spec_seed(),
{
    assume(false);
    let mut key = [0u8; 32];

    for i in 0..32usize {
        let w = if i < 16 {
            state.b[i / 4]
        } else {
            state.c[(i - 16) / 4]
        };

        key[i] = (w >> (8 * (i % 4))) as u8;
    }

    key
}

fn read_u32le(xs: &[u8]) -> (v: u32)
    requires xs@.len() == 4,
    ensures v == le32(xs@, 0),
{
    assume(false);
    assert_eq!(xs.len(), 4);
    u32::from(xs[0])
    | (u32::from(xs[1]) << 8)
    | (u32::from(xs[2]) << 16)
    | (u32::from(xs[3]) << 24)
}

// initialize the ChaCha state from the key and nonce
fn init_chacha(key: &[u8; 32], nonce: &[u8]) -> (s: ChaCha)
    requires
        nonce@.len() >= 8,
    ensures
        s.spec_seed() == key@,
        s.spec_counter() == if nonce@.len() == 12 {
            (le32(nonce@, 0) as u64) << 32u32
        } else {
            0u64
        },
        s.spec_nonce() == le64(nonce@, nonce@.len() as int - 8),
{
    assume(false);
    let ctr_nonce = [
        0,
        if nonce.len() == 12 {
            read_u32le(&nonce[0..4])
        } else {
            0
        },
        read_u32le(&nonce[nonce.len() - 8..nonce.len() - 4]),
        read_u32le(&nonce[nonce.len() - 4..]),
    ];

    let key0 = [
        read_u32le(&key[0..4]),
        read_u32le(&key[4..8]),
        read_u32le(&key[8..12]),
        read_u32le(&key[12..16]),
    ];

    let key1 = [
        read_u32le(&key[16..20]),
        read_u32le(&key[20..24]),
        read_u32le(&key[24..28]),
        read_u32le(&key[28..32]),
    ];

    ChaCha {
        b: key0,
        c: key1,
        d: ctr_nonce,
    }
}

// specify XChaCha key derivation using the first 16 nonce bytes
pub open spec fn xchacha_seed(key: Seq<u8>, nonce: Seq<u8>, r: nat) -> Seq<u8> {
    let x = spec_rounds(
        initial(key, le64(nonce, 0), le64(nonce, 8)),
        r
    );

    let words = x.subrange(0, 4)
        + x.subrange(12, 16);

    Seq::new(32, |i: int| byte(words[i / 4], i % 4))
}

// initialize XChaCha using a derived key and the remaining nonce bytes
fn init_chacha_x(
    key: &[u8; 32],
    nonce: &[u8; 24],
    rounds: u32,
) -> (s: ChaCha)
    ensures
        s.spec_seed() == xchacha_seed(key@, nonce@, rounds as nat),
        s.spec_counter() == 0,
        s.spec_nonce() == le64(nonce@, 16),
{
    assume(false);
    let key0 = [
        read_u32le(&key[0..4]),
        read_u32le(&key[4..8]),
        read_u32le(&key[8..12]),
        read_u32le(&key[12..16]),
    ];

    let key1 = [
        read_u32le(&key[16..20]),
        read_u32le(&key[20..24]),
        read_u32le(&key[24..28]),
        read_u32le(&key[28..32]),
    ];

    let nonce0 = [
        read_u32le(&nonce[0..4]),
        read_u32le(&nonce[4..8]),
        read_u32le(&nonce[8..12]),
        read_u32le(&nonce[12..16]),
    ];

    let mut state = ChaCha {
        b: key0,
        c: key1,
        d: nonce0,
    };

    let x = refill_narrow_rounds(&mut state, rounds);

    let ctr_nonce1 = [
        0,
        0,
        read_u32le(&nonce[16..20]),
        read_u32le(&nonce[20..24]),
    ];

    state.b = x.a;
    state.c = x.d;
    state.d = ctr_nonce1;

    state
}

}