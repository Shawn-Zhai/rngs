//! Verified client code that uses only the public specifications of the generators: what a
//! caller can now prove (see "Issues in the specifications" in ISSUES.md). Against the
//! specifications of `../verus/`, even the simplest of these fail: that `get_word_pos()` is 1 after
//! `from_seed` and one `next_u32` (positions after output were specified only modulo 2^68), that a
//! generator made `From` a new core is at position 0 (the buffer was unspecified), and that two
//! generators from the same seed are `==` (`eq` was unspecified). It also checks the contracts of
//! the derived `Clone` and `PartialEq` implementations.
//!
//! This module is not part of a normal build.

#![allow(dead_code)]

use crate::chacha::abstract20;
use crate::guts::ChaCha;
use crate::{ChaCha20Core, ChaCha20Rng};
use rand_core::block::Generator;
use rand_core::{SeedableRng, TryRng};
use vstd::prelude::*;

verus! {

/// Exact positions after output, seeking and changing the stream.
fn exact_positions(seed: [u8; 32]) {
    let mut r = ChaCha20Rng::from_seed(seed);
    assert(r.initialized(seed@));
    let _ = r.try_next_u32();
    proof { r.lemma_wf_index_ok(); }
    let p = r.get_word_pos();
    assert(p == 1);
    let _ = r.try_next_u64();
    proof { r.lemma_wf_index_ok(); }
    let p = r.get_word_pos();
    assert(p == 3);
    let mut buf = [0u8; 9];
    let _ = r.try_fill_bytes(&mut buf);
    proof { r.lemma_wf_index_ok(); }
    let p = r.get_word_pos();
    assert(p == 6);
    r.set_word_pos(100);
    r.set_stream(7);
    proof { r.lemma_wf_index_ok(); }
    let p = r.get_word_pos();
    assert(p == 100);
    let s = r.get_stream();
    assert(s == 7);
}

/// A generator built from a core starts at the core's block counter, with an empty buffer.
fn from_core(seed: [u8; 32]) {
    let core = ChaCha20Core::from_seed(seed);
    let mut r = ChaCha20Rng::from(core);
    proof { r.lemma_wf_index_ok(); }
    let p = r.get_word_pos();
    assert(p == 0);
    let x = r.try_next_u32();
    let mut s = ChaCha20Rng::from_seed(seed);
    let y = s.try_next_u32();
    assert(x == y);
}

/// `==` compares seeds, streams and positions.
fn equality(seed: [u8; 32]) {
    let a = ChaCha20Rng::from_seed(seed);
    let mut b = ChaCha20Rng::from_seed(seed);
    proof { a.lemma_wf_index_ok(); b.lemma_wf_index_ok(); }
    let e = a == b;
    assert(e);
    let _ = b.try_next_u32();
    proof { b.lemma_wf_index_ok(); }
    let e = a == b;
    assert(!e);
}

/// The developer's specification of `ChaCha`'s `clone` and `eq` (commented out in
/// `verus_human_writtent_spec/src/guts.rs`), for the derived implementations: the clone is the same
/// state, and `==` is `same`.
fn chacha_clone_eq(key: [u8; 32]) {
    let c = ChaCha::new(&key, &[0u8; 8]);
    let s = c.clone();
    assert(s.same(&c));
    let e = c == s;
    assert(e == c.same(&s));
    assert(e);
}

/// The cores: a clone is equal, and `==` compares the seed, counter and stream.
fn core_clone_eq(seed: [u8; 32]) {
    let c = ChaCha20Core::from_seed(seed);
    let d = c.clone();
    proof { c.lemma_clone(&d); }
    assert(d == c);
    let e = c == d;
    assert(e);
    let mut x = ChaCha20Core::from_seed(seed);
    let mut out = [0u32; 64];
    x.generate(&mut out);
    let e = c == x;
    assert(!e);  // the counter has advanced
}

/// The generators: a clone is equal to the original, so it produces the same outputs.
fn rng_clone(seed: [u8; 32]) {
    let mut r = ChaCha20Rng::from_seed(seed);
    let _ = r.try_next_u32();
    let mut d = r.clone();
    proof { r.lemma_clone(&d); }
    assert(d == r);
    let x = r.try_next_u64();
    let y = d.try_next_u64();
    assert(x == y);
}

/// Issue 1 in ISSUES.md, proved from the specifications: 15 words after seeking to
/// 2^68 - 11, `get_word_pos` returns 2^68 + 4, not 4.
fn issue_1(seed: [u8; 32]) {
    let mut a = ChaCha20Rng::from_seed(seed);
    a.set_word_pos(295147905179352825845);  // 2^68 - 11
    assert(a.cursor() == (3u64, 5usize));
    let mut i = 0;
    while i < 15
        invariant
            0 <= i <= 15,
            a.wf(),
            a.cursor() == (3u64, (5 + i) as usize),
        decreases 15 - i,
    {
        let _ = a.try_next_u32();
        i += 1;
    }
    proof { a.lemma_wf_index_ok(); }
    let p = a.get_word_pos();
    assert(p == 295147905179352825860);  // 2^68 + 4
    let mut b = ChaCha20Rng::from_seed(seed);
    b.set_word_pos(4);
    proof { b.lemma_wf_index_ok(); }
    // the same position modulo 2^68 (so the same outputs), but `==` is false
    assert(a.canonical_pos() == b.canonical_pos());
    let e = a == b;
    assert(!e);
}

/// Issue 1: converting to the abstract state (what serialization writes) and back (what
/// deserialization does) does not give back an equal generator.
fn serde_round_trip(seed: [u8; 32]) {
    let mut a = ChaCha20Rng::from_seed(seed);
    a.set_word_pos(295147905179352825845);  // 2^68 - 11
    let mut i = 0;
    while i < 15
        invariant
            0 <= i <= 15,
            a.wf(),
            a.cursor() == (3u64, (5 + i) as usize),
        decreases 15 - i,
    {
        let _ = a.try_next_u32();
        i += 1;
    }
    proof { a.lemma_wf_index_ok(); }
    let abs = abstract20::ChaCha20Rng::from(&a);
    let back = ChaCha20Rng::from(&abs);
    proof { back.lemma_wf_index_ok(); }
    let e = a == back;
    assert(!e);
}

} // verus!
