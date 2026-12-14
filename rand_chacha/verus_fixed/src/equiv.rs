//! Claude's specification of the ChaCha core (`guts.rs`, after RFC 8439) and the developer's
//! reference specification (`reference.rs`) agree: the quarter round, the rounds, the block
//! function, the four-block output, the keystream words and bytes, and the XChaCha key.
//!
//! The two specifications were written independently, with different definitions (wrapping
//! operations of `u32` and `u64` against arithmetic modulo 2^32 and 2^64, words against bytes of
//! the seed, `Seq` concatenation against `seq!` literals), so these lemmas check each against the
//! other.
//!
//! This module contains only specification and proof functions; it is not part of a normal build.

use crate::guts::{
    ChaCha, chacha_block, chacha_constants, column_round, diagonal_round, double_rounds,
    quarter_round,
};
use crate::reference as hs;
use crate::simd::{byte_of, hi, join, le_bytes, le_word, le_words, lo};
use vstd::prelude::*;

verus! {

// ================================================================================ words

/// `wrapping_add` is addition modulo 2^32.
pub(crate) proof fn lemma_add32(a: u32, b: u32)
    ensures
        a.wrapping_add(b) == hs::add32(a, b),
        hs::add32(a, b) == hs::add32(b, a),
{
}

/// `rotate_left` by `n < 32` is the reference rotation.
pub(crate) proof fn lemma_rotl(x: u32, n: u32)
    requires
        n < 32,
    ensures
        x.rotate_left(n) == hs::spec_rotl(x, n),
{
}

/// The quarter rounds agree.
pub(crate) proof fn lemma_quarter_round(a: u32, b: u32, c: u32, d: u32)
    ensures
        quarter_round(a, b, c, d) == hs::qr(a, b, c, d),
{
    let a1 = a.wrapping_add(b);
    lemma_add32(a, b);
    let d1 = (d ^ a1).rotate_left(16);
    lemma_rotl(d ^ a1, 16);
    let c1 = c.wrapping_add(d1);
    lemma_add32(c, d1);
    let b1 = (b ^ c1).rotate_left(12);
    lemma_rotl(b ^ c1, 12);
    let a2 = a1.wrapping_add(b1);
    lemma_add32(a1, b1);
    let d2 = (d1 ^ a2).rotate_left(8);
    lemma_rotl(d1 ^ a2, 8);
    let c2 = c1.wrapping_add(d2);
    lemma_add32(c1, d2);
    lemma_rotl(b1 ^ c2, 7);
}

/// A quarter round at four positions agrees.
pub(crate) proof fn lemma_qr_at(s: Seq<u32>, x: int, y: int, z: int, w: int)
    ensures
        crate::guts::qr_at(s, x, y, z, w) == hs::qr_at(s, x, y, z, w),
{
    lemma_quarter_round(s[x], s[y], s[z], s[w]);
}

pub(crate) proof fn lemma_column_round(s: Seq<u32>)
    ensures
        column_round(s) == hs::column(s),
{
    let s1 = crate::guts::qr_at(s, 0, 4, 8, 12);
    let s2 = crate::guts::qr_at(s1, 1, 5, 9, 13);
    let s3 = crate::guts::qr_at(s2, 2, 6, 10, 14);
    lemma_qr_at(s, 0, 4, 8, 12);
    lemma_qr_at(s1, 1, 5, 9, 13);
    lemma_qr_at(s2, 2, 6, 10, 14);
    lemma_qr_at(s3, 3, 7, 11, 15);
}

pub(crate) proof fn lemma_diagonal_round(s: Seq<u32>)
    ensures
        diagonal_round(s) == hs::diagonal(s),
{
    let s1 = crate::guts::qr_at(s, 0, 5, 10, 15);
    let s2 = crate::guts::qr_at(s1, 1, 6, 11, 12);
    let s3 = crate::guts::qr_at(s2, 2, 7, 8, 13);
    lemma_qr_at(s, 0, 5, 10, 15);
    lemma_qr_at(s1, 1, 6, 11, 12);
    lemma_qr_at(s2, 2, 7, 8, 13);
    lemma_qr_at(s3, 3, 4, 9, 14);
}

/// `n` double rounds agree.
pub(crate) proof fn lemma_double_rounds(s: Seq<u32>, n: nat)
    ensures
        double_rounds(s, n) == hs::spec_rounds(s, n),
    decreases n,
{
    if n > 0 {
        let p = double_rounds(s, (n - 1) as nat);
        lemma_double_rounds(s, (n - 1) as nat);
        lemma_column_round(p);
        lemma_diagonal_round(column_round(p));
    }
}

/// The double rounds keep the length of the state.
pub(crate) proof fn lemma_double_rounds_len(s: Seq<u32>, n: nat)
    requires
        s.len() == 16,
    ensures
        double_rounds(s, n).len() == 16,
    decreases n,
{
    if n > 0 {
        lemma_double_rounds_len(s, (n - 1) as nat);
    }
}

// ================================================================== bytes and 64-bit values

/// Byte `j` of a word.
pub(crate) proof fn lemma_byte(w: u32, j: int)
    requires
        0 <= j < 4,
    ensures
        hs::byte(w, j) == byte_of(w, j),
{
    if j == 0 {
        assert((w >> 0u32) & 255u32 == w & 0xffu32) by (bit_vector);
    } else if j == 1 {
        assert((w >> 8u32) & 255u32 == (w >> 8u32) & 0xffu32) by (bit_vector);
    } else if j == 2 {
        assert((w >> 16u32) & 255u32 == (w >> 16u32) & 0xffu32) by (bit_vector);
    } else {
        assert((w >> 24u32) & 255u32 == (w >> 24u32) & 0xffu32) by (bit_vector);
    }
}

/// Joining two words.
pub(crate) proof fn lemma_join64(l: u32, h: u32)
    ensures
        hs::join64(l, h) == join(l, h),
{
    assert((l as u64) | ((h as u64) << 32u32) == (l as u64) | ((h as u64) << 32u64))
        by (bit_vector);
}

/// The low and high words of a 64-bit value.
pub(crate) proof fn lemma_lo_hi(x: u64)
    ensures
        ((x as int) % hs::word_modulus()) as u32 == lo(x),
        (x >> 32u32) as u32 == hi(x),
{
    assert((x >> 32u32) == (x >> 32u64)) by (bit_vector);
    assert(((x as int) % 4294967296int) as u32 == x as u32) by (bit_vector);
}

/// A word read from four bytes at a byte offset (reference) and at a word index (`le_word`).
pub(crate) proof fn lemma_le32_le_word(s: Seq<u8>, i: int)
    ensures
        hs::le32(s, 4 * i) == le_word(s, i),
{
}

/// The four little-endian bytes of a word, read back.
pub(crate) proof fn lemma_le32_of_bytes(w: u32)
    ensures
        (byte_of(w, 0) as u32) | ((byte_of(w, 1) as u32) << 8u32) | ((byte_of(w, 2) as u32)
            << 16u32) | ((byte_of(w, 3) as u32) << 24u32) == w,
{
    assert(((w & 0xff) as u8 as u32) | (((((w >> 8u32) & 0xff) as u8) as u32) << 8u32) | (((((w
        >> 16u32) & 0xff) as u8) as u32) << 16u32) | (((((w >> 24u32) & 0xff) as u8) as u32)
        << 24u32) == w) by (bit_vector);
}

/// Reading word `k` of the little-endian bytes of words gives word `k` back.
pub(crate) proof fn lemma_le32_le_bytes(key: Seq<u32>, k: int)
    requires
        0 <= k < key.len(),
    ensures
        hs::le32(le_bytes(key), 4 * k) == key[k],
{
    let b = le_bytes(key);
    assert((4 * k) / 4 == k && (4 * k) % 4 == 0);
    assert((4 * k + 1) / 4 == k && (4 * k + 1) % 4 == 1);
    assert((4 * k + 2) / 4 == k && (4 * k + 2) % 4 == 2);
    assert((4 * k + 3) / 4 == k && (4 * k + 3) % 4 == 3);
    assert(b[4 * k] == byte_of(key[k], 0));
    assert(b[4 * k + 1] == byte_of(key[k], 1));
    assert(b[4 * k + 2] == byte_of(key[k], 2));
    assert(b[4 * k + 3] == byte_of(key[k], 3));
    lemma_le32_of_bytes(key[k]);
}

/// The reference seed of a ChaCha state is the little-endian bytes of its key rows.
pub(crate) proof fn lemma_spec_seed(st: ChaCha)
    ensures
        st.spec_seed() == le_bytes(st.b_words()) + le_bytes(st.c_words()),
        st.spec_seed() == le_bytes(st.key()),
{
    let words = st.b.d@ + st.c.d@;
    assert forall|i: int| 0 <= i < 32 implies #[trigger] st.spec_seed()[i] == (le_bytes(
        st.b_words(),
    ) + le_bytes(st.c_words()))[i] by {
        lemma_byte(words[i / 4], i % 4);
        if i >= 16 {
            assert((i - 16) / 4 == i / 4 - 4);
            assert((i - 16) % 4 == i % 4);
        }
    }
    assert(st.spec_seed() =~= le_bytes(st.b_words()) + le_bytes(st.c_words()));
    assert forall|i: int| 0 <= i < 32 implies #[trigger] st.spec_seed()[i] == le_bytes(
        st.key(),
    )[i] by {
        lemma_byte(words[i / 4], i % 4);
    }
    assert(st.spec_seed() =~= le_bytes(st.key()));
}

/// The reference counter and nonce of a ChaCha state.
pub(crate) proof fn lemma_spec_counter_nonce(st: ChaCha)
    ensures
        st.spec_counter() == st.block_pos(),
        st.spec_nonce() == st.nonce(),
{
    lemma_join64(st.d.d@[0], st.d.d@[1]);
    lemma_join64(st.d.d@[2], st.d.d@[3]);
}

/// The two specifications of the state agree on the key: words `k` of the seed bytes.
pub(crate) open spec fn seed_has_key(seed: Seq<u8>, key: Seq<u32>) -> bool {
    &&& key.len() == 8
    &&& forall|k: int| 0 <= k < 8 ==> hs::le32(seed, 4 * k) == #[trigger] key[k]
}

pub(crate) proof fn lemma_seed_has_key(key: Seq<u32>)
    requires
        key.len() == 8,
    ensures
        seed_has_key(le_bytes(key), key),
{
    assert forall|k: int| 0 <= k < 8 implies hs::le32(le_bytes(key), 4 * k)
        == #[trigger] key[k] by {
        lemma_le32_le_bytes(key, k);
    }
}

// ======================================================================== the block function

/// The reference input state of a block.
pub(crate) proof fn lemma_initial(seed: Seq<u8>, key: Seq<u32>, c: u64, s: u64)
    requires
        seed_has_key(seed, key),
    ensures
        hs::initial(seed, c, s) == chacha_constants() + key + seq![lo(c), hi(c), lo(s), hi(s)],
{
    lemma_lo_hi(c);
    lemma_lo_hi(s);
    assert(hs::le32(seed, 0) == key[0]);
    assert(hs::le32(seed, 4) == key[1]);
    assert(hs::le32(seed, 8) == key[2]);
    assert(hs::le32(seed, 12) == key[3]);
    assert(hs::le32(seed, 16) == key[4]);
    assert(hs::le32(seed, 20) == key[5]);
    assert(hs::le32(seed, 24) == key[6]);
    assert(hs::le32(seed, 28) == key[7]);
    assert(hs::initial(seed, c, s) =~= chacha_constants() + key + seq![lo(c), hi(c), lo(s), hi(s)]);
}

/// The block functions agree: the reference block with seed bytes, stream `s` and counter `c` is
/// the RFC 8439 block function of the state built from the key words.
pub(crate) proof fn lemma_block(seed: Seq<u8>, key: Seq<u32>, s: u64, c: u64, r: nat)
    requires
        seed_has_key(seed, key),
    ensures
        hs::block(seed, s, c, r) == chacha_block(
            chacha_constants() + key + seq![lo(c), hi(c), lo(s), hi(s)],
            r,
        ),
{
    hide(hs::spec_rounds);
    hide(double_rounds);
    let x = hs::initial(seed, c, s);
    lemma_initial(seed, key, c, s);
    lemma_double_rounds(x, r);
    lemma_double_rounds_len(x, r);
    let y = double_rounds(x, r);
    assert forall|j: int| 0 <= j < 16 implies #[trigger] hs::block(seed, s, c, r)[j]
        == chacha_block(x, r)[j] by {
        lemma_add32(y[j], x[j]);
    }
    assert(hs::block(seed, s, c, r) =~= chacha_block(x, r));
}

/// Counter arithmetic: adding a small number with wrap-around.
pub(crate) proof fn lemma_counter_add(c: u64, i: u64)
    ensures
        hs::counter_add(c, i as int) == c.wrapping_add(i),
{
}

/// The four blocks of `refill4`: the reference `wide` of the state's seed, stream and counter.
pub(crate) proof fn lemma_wide(st: ChaCha, r: nat)
    ensures
        hs::wide(st.spec_seed(), st.spec_nonce(), st.spec_counter(), r) == st.keystream4(r),
{
    hide(hs::block);
    hide(chacha_block);
    let seed = st.spec_seed();
    let key = st.key();
    let s = st.spec_nonce();
    let c = st.spec_counter();
    lemma_spec_seed(st);
    lemma_spec_counter_nonce(st);
    lemma_seed_has_key(key);
    crate::simd::lemma_split_join(st.d_words()[2], st.d_words()[3]);
    assert forall|i: u64| 0 <= i < 4 implies #[trigger] hs::block(
        seed,
        s,
        c.wrapping_add(i),
        r,
    ) == chacha_block(st.block_input(i), r) by {
        lemma_block(seed, key, s, c.wrapping_add(i), r);
        assert(st.block_input(i) =~= chacha_constants() + key + seq![
            lo(c.wrapping_add(i)),
            hi(c.wrapping_add(i)),
            lo(s),
            hi(s),
        ]);
    }
    lemma_counter_add(c, 1);
    lemma_counter_add(c, 2);
    lemma_counter_add(c, 3);
    assert(c.wrapping_add(0) == c);
    assert(hs::block(seed, s, c.wrapping_add(0), r) == chacha_block(st.block_input(0), r));
    assert(hs::block(seed, s, c.wrapping_add(1), r) == chacha_block(st.block_input(1), r));
    assert(hs::block(seed, s, c.wrapping_add(2), r) == chacha_block(st.block_input(2), r));
    assert(hs::block(seed, s, c.wrapping_add(3), r) == chacha_block(st.block_input(3), r));
}

// ============================================================================ the keystream

/// The keystream words agree.
pub(crate) proof fn lemma_word(seed: Seq<u8>, key: Seq<u32>, s: u64, p: int, r: nat)
    requires
        seed_has_key(seed, key),
    ensures
        hs::word(seed, s, p, r) == crate::chacha::keystream_word(key, s, r, p),
{
    reveal(crate::chacha::keystream_word);
    let q = p % hs::period();
    lemma_block(seed, key, s, (q / 16) as u64, r);
}

/// The keystream bytes agree: the reference `output_bytes` are the first `n` little-endian bytes
/// of the next `ceil(n / 4)` keystream words.
pub(crate) proof fn lemma_output_bytes(seed: Seq<u8>, key: Seq<u32>, s: u64, p: int, n: nat, r: nat)
    requires
        seed_has_key(seed, key),
    ensures
        hs::output_bytes(seed, s, p, n, r) == le_bytes(
            Seq::new(((n + 3) / 4) as nat, |k: int| crate::chacha::keystream_word(key, s, r, p + k)),
        ).take(n as int),
{
    let ws = Seq::new(((n + 3) / 4) as nat, |k: int| crate::chacha::keystream_word(key, s, r, p + k));
    assert forall|j: int| 0 <= j < n implies #[trigger] hs::output_bytes(seed, s, p, n, r)[j]
        == le_bytes(ws).take(n as int)[j] by {
        lemma_word(seed, key, s, p + j / 4, r);
        lemma_byte(hs::word(seed, s, p + j / 4, r), j % 4);
        assert(j / 4 < (n + 3) / 4);
    }
    assert(hs::output_bytes(seed, s, p, n, r) =~= le_bytes(ws).take(n as int));
}


// =================================================================== the ChaCha state's API

/// The last row that `ChaCha::new` builds from a nonce (Claude's specification).
pub(crate) open spec fn new_d_words(nonce: Seq<u8>) -> Seq<u32> {
    seq![
        0u32,
        if nonce.len() == 12 { le_word(nonce, 0) } else { 0u32 },
        le_word(nonce.subrange(nonce.len() - 8, nonce.len() - 4), 0),
        le_word(nonce.subrange(nonce.len() - 4, nonce.len() as int), 0),
    ]
}

/// `ChaCha::new`: the developer's postconditions follow from Claude's, for any state.
pub(crate) proof fn lemma_new(key: Seq<u8>, nonce: Seq<u8>)
    requires
        key.len() == 32,
        nonce.len() >= 8,
    ensures
        forall|st: ChaCha|
            #![trigger st.spec_seed()]
            st.b.d@ == le_words(key.subrange(0, 16)) && st.c.d@ == le_words(key.subrange(16, 32))
                ==> st.spec_seed() == key,
        forall|st: ChaCha|
            #![trigger st.spec_counter()]
            st.d.d@ == new_d_words(nonce) ==> st.spec_counter() == if nonce.len() == 12 {
                (hs::le32(nonce, 0) as u64) << 32u32
            } else {
                0u64
            },
        forall|st: ChaCha|
            #![trigger st.spec_nonce()]
            st.d.d@ == new_d_words(nonce) ==> st.spec_nonce() == hs::le64(
                nonce,
                nonce.len() as int - 8,
            ),
{
    crate::simd::lemma_le_bytes_words(key.subrange(0, 16));
    crate::simd::lemma_le_bytes_words(key.subrange(16, 32));
    assert(key =~= key.subrange(0, 16) + key.subrange(16, 32));
    assert forall|st: ChaCha|
        st.b.d@ == le_words(key.subrange(0, 16)) && st.c.d@ == le_words(key.subrange(16, 32))
        implies #[trigger] st.spec_seed() == key by {
        lemma_spec_seed(st);
    }
    let x = le_word(nonce, 0);
    assert((0u32 as u64) | ((x as u64) << 32u32) == (x as u64) << 32u32) by (bit_vector);
    assert((0u32 as u64) | ((0u32 as u64) << 32u32) == 0u64) by (bit_vector);
    let n = nonce.len() as int;
    assert(le_word(nonce.subrange(n - 8, n - 4), 0) == hs::le32(nonce, n - 8));
    assert(le_word(nonce.subrange(n - 4, n), 0) == hs::le32(nonce, n - 4));
}

/// XChaCha's setup (`init_chacha_x`): the developer's postconditions follow from Claude's.
pub(crate) proof fn lemma_xchacha(key: Seq<u8>, nonce: Seq<u8>, rounds: nat)
    requires
        key.len() == 32,
        nonce.len() == 24,
    ensures
        forall|st: ChaCha|
            #[trigger] crate::guts::xchacha_state_ok(key, nonce, rounds, st) ==> {
                &&& st.spec_seed() == hs::xchacha_seed(key, nonce, rounds)
                &&& st.spec_counter() == 0
                &&& st.spec_nonce() == hs::le64(nonce, 16)
            },
{
    hide(hs::spec_rounds);
    hide(double_rounds);
    let kw = le_words(key);
    assert(seed_has_key(key, kw)) by {
        assert forall|k: int| 0 <= k < 8 implies hs::le32(key, 4 * k) == #[trigger] kw[k] by {
            lemma_le32_le_word(key, k);
        }
    }
    let c = hs::le64(nonce, 0);
    let s = hs::le64(nonce, 8);
    lemma_initial(key, kw, c, s);
    let l0 = hs::le32(nonce, 0);
    let l1 = hs::le32(nonce, 4);
    let l2 = hs::le32(nonce, 8);
    let l3 = hs::le32(nonce, 12);
    lemma_join64(l0, l1);
    lemma_join64(l2, l3);
    crate::simd::lemma_split_join(l0, l1);
    crate::simd::lemma_split_join(l2, l3);
    lemma_le32_le_word(nonce, 0);
    lemma_le32_le_word(nonce, 1);
    lemma_le32_le_word(nonce, 2);
    lemma_le32_le_word(nonce, 3);
    let input = chacha_constants() + kw + le_words(nonce.subrange(0, 16));
    assert(hs::initial(key, c, s) =~= input);
    lemma_double_rounds(input, rounds);
    assert((0u32 as u64) | ((0u32 as u64) << 32u32) == 0u64) by (bit_vector);
    lemma_le32_le_word(nonce, 4);
    lemma_le32_le_word(nonce, 5);
    assert forall|st: ChaCha| #[trigger] crate::guts::xchacha_state_ok(key, nonce, rounds, st)
        implies {
        &&& st.spec_seed() == hs::xchacha_seed(key, nonce, rounds)
        &&& st.spec_counter() == 0
        &&& st.spec_nonce() == hs::le64(nonce, 16)
    } by {
        let x = hs::spec_rounds(input, rounds);
        let words = x.subrange(0, 4) + x.subrange(12, 16);
        assert(words =~= st.b.d@ + st.c.d@);
        assert(st.spec_seed() =~= hs::xchacha_seed(key, nonce, rounds));
    }
}

/// The input state of a single block (`refill_narrow_rounds`) is the reference initial state.
pub(crate) proof fn lemma_narrow_input(st: ChaCha)
    ensures
        crate::guts::narrow_input(st) == hs::initial(st.spec_seed(), st.spec_counter(), st.spec_nonce()),
{
    hide(hs::initial);
    hide(ChaCha::spec_seed);
    let c = st.spec_counter();
    let s = st.spec_nonce();
    let d = st.d.d@;
    assert(seq![lo(c), hi(c), lo(s), hi(s)] == d) by {
        lemma_spec_counter_nonce(st);
        crate::simd::lemma_split_join(d[0], d[1]);
        crate::simd::lemma_split_join(d[2], d[3]);
        assert(seq![lo(c), hi(c), lo(s), hi(s)] =~= d);
    }
    assert(crate::guts::narrow_input(st) == chacha_constants() + st.key() + d) by {
        assert(crate::guts::narrow_input(st) =~= chacha_constants() + st.key() + d);
    }
    assert(seed_has_key(st.spec_seed(), st.key())) by {
        reveal(ChaCha::spec_seed);
        lemma_spec_seed(st);
        lemma_seed_has_key(st.key());
    }
    assert(hs::initial(st.spec_seed(), c, s) == chacha_constants() + st.key() + seq![
        lo(c),
        hi(c),
        lo(s),
        hi(s),
    ]) by {
        reveal(hs::initial);
        lemma_initial(st.spec_seed(), st.key(), c, s);
    }
}

/// Setting a 64-bit value in two words of the last row (`set_stream_param`).
pub(crate) proof fn lemma_set_param(d: Seq<u32>, param: int, value: u64)
    requires
        d.len() == 4,
        0 <= param < 2,
    ensures
        ({
            let d2 = d.update(2 * param + 1, hi(value)).update(2 * param, lo(value));
            &&& hs::join64(d2[0], d2[1]) == if param == 0 { value } else { hs::join64(d[0], d[1]) }
            &&& hs::join64(d2[2], d2[3]) == if param == 1 { value } else { hs::join64(d[2], d[3]) }
        }),
{
    crate::simd::lemma_join_split(value);
    lemma_join64(lo(value), hi(value));
}

/// The block position advanced by `i` (`add_pos`, `d0123`, `refill4`).
pub(crate) proof fn lemma_advance_pos(d: Seq<u32>, i: u64)
    requires
        d.len() == 4,
    ensures
        ({
            let r = crate::guts::advance_pos(d, i);
            &&& hs::join64(r[0], r[1]) == hs::counter_add(hs::join64(d[0], d[1]), i as int)
            &&& r[2] == d[2]
            &&& r[3] == d[3]
        }),
{
    let x = join(d[0], d[1]).wrapping_add(i);
    crate::simd::lemma_join_split(x);
    lemma_join64(lo(x), hi(x));
    lemma_join64(d[0], d[1]);
}

/// Two ChaCha states are equal exactly when they have the same seed, counter and nonce (the
/// little-endian bytes of the key rows determine the rows).
pub(crate) broadcast proof fn lemma_same_iff(s1: ChaCha, s2: ChaCha)
    ensures
        #[trigger] s1.same(&s2) <==> {
            &&& s1.spec_seed() == s2.spec_seed()
            &&& s1.spec_counter() == s2.spec_counter()
            &&& s1.spec_nonce() == s2.spec_nonce()
        },
{
    if s1.spec_seed() == s2.spec_seed() && s1.spec_counter() == s2.spec_counter()
        && s1.spec_nonce() == s2.spec_nonce() {
        lemma_spec_seed(s1);
        lemma_spec_seed(s2);
        assert forall|k: int| 0 <= k < 8 implies s1.key()[k] == s2.key()[k] by {
            lemma_le32_le_bytes(s1.key(), k);
            lemma_le32_le_bytes(s2.key(), k);
        }
        assert(s1.b.d@ =~= s2.b.d@) by {
            assert forall|k: int| 0 <= k < 4 implies s1.b.d@[k] == s2.b.d@[k] by {
                assert(s1.key()[k] == s2.key()[k]);
            }
        }
        assert(s1.c.d@ =~= s2.c.d@) by {
            assert forall|k: int| 0 <= k < 4 implies s1.c.d@[k] == s2.c.d@[k] by {
                assert(s1.key()[k + 4] == s2.key()[k + 4]);
            }
        }
        lemma_join64(s1.d.d@[0], s1.d.d@[1]);
        lemma_join64(s2.d.d@[0], s2.d.d@[1]);
        lemma_join64(s1.d.d@[2], s1.d.d@[3]);
        lemma_join64(s2.d.d@[2], s2.d.d@[3]);
        crate::simd::lemma_split_join(s1.d.d@[0], s1.d.d@[1]);
        crate::simd::lemma_split_join(s2.d.d@[0], s2.d.d@[1]);
        crate::simd::lemma_split_join(s1.d.d@[2], s1.d.d@[3]);
        crate::simd::lemma_split_join(s2.d.d@[2], s2.d.d@[3]);
        assert(s1.d.d@ =~= s2.d.d@);
    }
}

/// The four last rows of `d0123`: the developer's postcondition follows from Claude's.
pub(crate) proof fn lemma_d0123(d: Seq<u32>)
    requires
        d.len() == 4,
    ensures
        forall|w: Seq<u32>|
            #![trigger crate::simd::lane(w, 0), crate::simd::lane(w, 1), crate::simd::lane(w, 2), crate::simd::lane(w, 3)]
            crate::simd::lane(w, 0) == crate::guts::advance_pos(d, 0) && crate::simd::lane(w, 1)
                == crate::guts::advance_pos(d, 1) && crate::simd::lane(w, 2) == crate::guts::advance_pos(
                d,
                2,
            ) && crate::simd::lane(w, 3) == crate::guts::advance_pos(d, 3) ==> forall|i: int|
                0 <= i < 4 ==> {
                    &&& hs::join64(#[trigger] crate::simd::lane(w, i)[0], crate::simd::lane(w, i)[1])
                        == hs::counter_add(hs::join64(d[0], d[1]), i)
                    &&& crate::simd::lane(w, i)[2] == d[2]
                    &&& crate::simd::lane(w, i)[3] == d[3]
                },
{
    lemma_advance_pos(d, 0);
    lemma_advance_pos(d, 1);
    lemma_advance_pos(d, 2);
    lemma_advance_pos(d, 3);
    assert forall|w: Seq<u32>|
        #![trigger crate::simd::lane(w, 0), crate::simd::lane(w, 1), crate::simd::lane(w, 2), crate::simd::lane(w, 3)]
        crate::simd::lane(w, 0) == crate::guts::advance_pos(d, 0) && crate::simd::lane(w, 1)
            == crate::guts::advance_pos(d, 1) && crate::simd::lane(w, 2) == crate::guts::advance_pos(
            d,
            2,
        ) && crate::simd::lane(w, 3) == crate::guts::advance_pos(d, 3) implies forall|i: int|
            0 <= i < 4 ==> {
                &&& hs::join64(#[trigger] crate::simd::lane(w, i)[0], crate::simd::lane(w, i)[1])
                    == hs::counter_add(hs::join64(d[0], d[1]), i)
                &&& crate::simd::lane(w, i)[2] == d[2]
                &&& crate::simd::lane(w, i)[3] == d[3]
            } by {
        assert forall|i: int| 0 <= i < 4 implies {
            &&& hs::join64(#[trigger] crate::simd::lane(w, i)[0], crate::simd::lane(w, i)[1])
                == hs::counter_add(hs::join64(d[0], d[1]), i)
            &&& crate::simd::lane(w, i)[2] == d[2]
            &&& crate::simd::lane(w, i)[3] == d[3]
        } by {
            if i == 0 {
            } else if i == 1 {
            } else if i == 2 {
            } else {
            }
        }
    }
}

} // verus!
