//! The reference specification written by the developer (`../verus_human_writtent_spec/`).
//!
//! The specification functions below are copied unchanged from
//! `verus_human_writtent_spec/src/guts.rs` (ChaCha core) and
//! `verus_human_writtent_spec/src/chacha.rs` (RNG positions and output), only collected in one
//! module, because `guts.rs` already has functions named `qr_at` and `double_round` (Claude's
//! specification, which follows RFC 8439). Every public function of the crate is specified both
//! ways: with Claude's specification and with the developer's clauses written in terms of these
//! functions. `equiv.rs` proves that the two specifications of the ChaCha core agree.
//!
//! This module contains only specification functions; it is not part of a normal build.

use vstd::prelude::*;

verus! {

// ============================================================================ from guts.rs

// modulus for 32-bit arithmetic
pub open spec fn word_modulus() -> int { 4294967296int }

// specify wrapping addition of two u32 words
pub open spec fn add32(a: u32, b: u32) -> u32 {
    ((a as int + b as int) % word_modulus()) as u32
}

// specify left rotation of a 32-bit word
pub open spec fn spec_rotl(x: u32, n: u32) -> u32 {
    if n == 0 { x } else { (x << n) | (x >> ((32int - n as int) as u32)) }
}

// specify right rotation of a 32-bit word
pub open spec fn spec_rotr(x: u32, n: u32) -> u32 {
    if n == 0 { x } else { (x >> n) | (x << ((32int - n as int) as u32)) }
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

// specify the lane permutation that aligns diagonals into columns
pub open spec fn diagonalize_words(x: Seq<u32>) -> Seq<u32> {
    seq![
        x[0],  x[1],  x[2],  x[3],
        x[5],  x[6],  x[7],  x[4],
        x[10], x[11], x[8],  x[9],
        x[15], x[12], x[13], x[14]
    ]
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

// ========================================================================== from chacha.rs

// number of words in a complete counter cycle (2^68)
pub open spec fn period() -> int {
    295147905179352825856int
}

// return the word position reported by the original getter
pub open spec fn raw_pos(c: u64, index: usize) -> int {
    if index == 64 {
        (c as int) * 16
    } else {
        (counter_add(c, -4) as int) * 16 + index as int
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
        (counter_add(b, 4), i)
    }
}

// return the counter and buffer index after consuming n words
pub open spec fn advance_cursor(c: u64, i: usize, n: int) -> (u64, usize) {
    if n <= 64 - i as int {
        (c, (i as int + n) as usize)
    } else {
        let left = n - (64 - i as int);
        (counter_add(c, 4 * ((left + 63) / 64)),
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
    block(seed, s, (q / 16) as u64, r)[q % 16]
}

// specify n output bytes starting at a word position p
pub open spec fn output_bytes(
    seed: Seq<u8>, s: u64, p: int, n: nat, r: nat
) -> Seq<u8> {
    Seq::new(n, |j: int| {
        let word_pos = p + j / 4;
        let byte_index = j % 4;
        let w = word(seed, s, word_pos, r);
        byte(w, byte_index)
    })
}

// number of whole words consumed when filling n bytes
pub open spec fn words_for_bytes(n: int) -> int {
    (n + 3) / 4
}

} // verus!
