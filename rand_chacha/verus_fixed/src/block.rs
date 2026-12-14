//! A verified copy of the part of `rand_core::block` (rand_core 0.10.1) that this crate uses:
//! `BlockRng` over a [`Generator`] of `u32` words.
//!
//! `rand_core::block::BlockRng` keeps its buffer in a private field and uses iterator adapters and
//! closures (`fill_bytes`), none of which Verus can reason about. This copy has the same fields,
//! the same buffer layout (the read index is stored in `results[0]`) and the same behaviour as
//! rand_core 0.10.1 for `Generator<Output = [u32; N]>`: `rand_core::utils::Word` is sealed, so
//! the generic word conversions are written out for `u32` (`W::default()` is `0`,
//! `W::from_usize(i)` is `i as u32` and `into_usize` is `as usize` for the values that occur,
//! `to_le_bytes` is `u32_to_le_bytes`), and `fill_bytes` copies with loops instead of
//! `chunks_exact_mut`/`zip`/`for_each`. Its `Debug` and `Drop` implementations are in
//! `trusted.rs`.
//!
//! Specification: `view()` is the buffer and the core; `step_view` is the effect of producing one
//! word (`next_word`), and every method that produces words is specified as a number of steps.

use rand_core::block::Generator;
use vstd::prelude::*;

verus! {

/// RNG functionality for a block [`Generator`]
///
/// This type encompasses a [`Generator`] [`core`](Self::core) and a buffer.
/// It provides optimized implementations of methods required by an [`Rng`].
///
/// All values are consumed in-order of generation. No whole words (e.g. `u32`
/// or `u64`) are discarded, though where a word is partially used (e.g. for a
/// byte-fill whose length is not a multiple of the word size) the rest of the
/// word is discarded.
///
/// [`Rng`]: rand_core::Rng
#[derive(Clone)]
pub struct BlockRng<G: Generator> {
    pub(crate) results: G::Output,
    /// The *core* part of the RNG, implementing the `generate` function.
    pub core: G,
}

/// Little-endian bytes of a word (`u32::to_le_bytes`).
#[inline(always)]
pub(crate) fn u32_to_le_bytes(w: u32) -> (r: [u8; 4])
    ensures
        r@ == crate::simd::le_bytes(seq![w]),
{
    let r = [(w & 0xff) as u8, ((w >> 8) & 0xff) as u8, ((w >> 16) & 0xff) as u8, ((w >> 24) & 0xff) as u8];
    assert(r@ =~= crate::simd::le_bytes(seq![w]));
    r
}

/// Appending a word appends its four bytes.
pub proof fn lemma_le_bytes_push(ws: Seq<u32>, w: u32)
    ensures
        crate::simd::le_bytes(ws.push(w)) == crate::simd::le_bytes(ws) + crate::simd::le_bytes(
            seq![w],
        ),
{
    let n = ws.len();
    assert forall|k: int| 0 <= k < 4 * n + 4 implies #[trigger] crate::simd::le_bytes(ws.push(w))[k]
        == (crate::simd::le_bytes(ws) + crate::simd::le_bytes(seq![w]))[k] by {
        if k < 4 * n {
            assert(k / 4 < n);
        } else {
            assert(k / 4 == n);
            assert((k - 4 * n) / 4 == 0);
            assert((k - 4 * n) % 4 == k % 4);
        }
    }
    assert(crate::simd::le_bytes(ws.push(w)) =~= crate::simd::le_bytes(ws) + crate::simd::le_bytes(
        seq![w],
    ));
}

impl<const N: usize, G: Generator<Output = [u32; N]>> BlockRng<G> {
    /// The block that the core's `generate` writes (see `trusted.rs`).
    pub open spec fn gen_output(core: G) -> Seq<u32> {
        <G as crate::trusted::external_specs::GeneratorSpec>::generate_output(&core)@
    }

    /// The core's state after `generate`.
    pub open spec fn gen_next(core: G) -> G {
        *<G as crate::trusted::external_specs::GeneratorSpec>::generate_next(&core)
    }

    /// The buffer (whose first word is the read index) and the core.
    pub open(crate) spec fn view(&self) -> (Seq<u32>, G) {
        (self.results@, self.core)
    }

    /// The read index of a view.
    pub open spec fn view_index(v: (Seq<u32>, G)) -> int {
        v.0[0] as int
    }

    /// The states that the methods below keep: the read index is in `1..=N`.
    pub open spec fn wf_view(v: (Seq<u32>, G)) -> bool {
        &&& 2 <= N <= u32::MAX
        &&& v.0.len() == N
        &&& 1 <= Self::view_index(v) <= N
    }

    pub open spec fn wf(&self) -> bool {
        Self::wf_view(self.view())
    }

    /// Producing one word: the next view and the word. When the buffer is used up, the core
    /// generates a new block first.
    pub open spec fn step_view(v: (Seq<u32>, G)) -> ((Seq<u32>, G), u32) {
        let i = Self::view_index(v);
        if i >= N {
            let block = Self::gen_output(v.1);
            ((block.update(0, 1u32), Self::gen_next(v.1)), block[0])
        } else {
            ((v.0.update(0, (i + 1) as u32), v.1), v.0[i])
        }
    }

    /// Producing `m` words: the view after them, and the words.
    pub open spec fn steps_view(v: (Seq<u32>, G), m: nat) -> ((Seq<u32>, G), Seq<u32>)
        decreases m,
    {
        if m == 0 {
            (v, Seq::empty())
        } else {
            let p = Self::steps_view(v, (m - 1) as nat);
            let s = Self::step_view(p.0);
            (s.0, p.1.push(s.1))
        }
    }

    pub proof fn lemma_step_wf(v: (Seq<u32>, G))
        requires
            Self::wf_view(v),
        ensures
            Self::wf_view(Self::step_view(v).0),
    {
    }

    /// One step.
    pub proof fn lemma_steps_1(v: (Seq<u32>, G))
        ensures
            Self::steps_view(v, 1) == (Self::step_view(v).0, seq![Self::step_view(v).1]),
    {
        assert(Self::steps_view(v, 0) == (v, Seq::<u32>::empty()));
        assert(seq![Self::step_view(v).1] =~= Seq::<u32>::empty().push(Self::step_view(v).1));
    }

    pub proof fn lemma_steps_wf(v: (Seq<u32>, G), m: nat)
        requires
            Self::wf_view(v),
        ensures
            Self::wf_view(Self::steps_view(v, m).0),
            Self::steps_view(v, m).1.len() == m,
        decreases m,
    {
        if m > 0 {
            Self::lemma_steps_wf(v, (m - 1) as nat);
            Self::lemma_step_wf(Self::steps_view(v, (m - 1) as nat).0);
        }
    }

    /// Create a new `BlockRng` from an existing RNG implementing
    /// `Generator`. Results will be generated on first use.
    #[inline]
    pub fn new(core: G) -> (r: BlockRng<G>)
        requires
            2 <= N <= u32::MAX,
        ensures
            r.wf(),
            r.view().1 == core,
            Self::view_index(r.view()) == N,
    {
        let mut results = [0u32; N];
        results[0] = N as u32;
        BlockRng { core, results }
    }

    /// Get the index into the result buffer.
    ///
    /// If this is equal to or larger than the size of the result buffer then
    /// the buffer is "empty" and `generate()` must be called to produce new
    /// results.
    #[inline(always)]
    fn index(&self) -> (r: usize)
        requires
            N > 0,
        ensures
            r == Self::view_index(self.view()),
    {
        self.results[0] as usize
    }

    #[inline(always)]
    fn set_index(&mut self, index: usize)
        requires
            0 < index <= N,
            N <= u32::MAX,
        ensures
            final(self).view() == (old(self).view().0.update(0, index as u32), old(self).view().1),
    {
        debug_assert!(0 < index && index <= N);
        self.results[0] = index as u32;
    }

    /// Re-generate buffer contents, skipping the first `n` words
    ///
    /// Existing buffer contents are discarded. A new set of results is
    /// generated (either immediately or when next required). The first `n`
    /// words are skipped (this may be used to set a specific word position).
    ///
    /// # Panics
    ///
    /// This method will panic if `n >= N` where `N` is the buffer size (in
    /// words).
    #[inline]
    pub fn reset_and_skip(&mut self, n: usize)
        requires
            2 <= N <= u32::MAX,
            n < N,
        ensures
            final(self).wf(),
            n == 0 ==> final(self).view() == (old(self).view().0.update(0, N as u32), old(self).view().1),
            n != 0 ==> final(self).view() == (
                Self::gen_output(old(self).view().1).update(0, n as u32),
                Self::gen_next(old(self).view().1),
            ),
    {
        if n == 0 {
            self.set_index(N);
            return;
        }
        assert!(n < N);
        self.core.generate(&mut self.results);
        self.set_index(n);
    }

    /// Get the number of words consumed since the start of the block
    ///
    /// The result is in the range `0..N` where `N` is the buffer size (in
    /// words).
    #[inline]
    pub fn word_offset(&self) -> (r: usize)
        requires
            N > 0,
        ensures
            r == if Self::view_index(self.view()) >= N {
                0
            } else {
                Self::view_index(self.view())
            },
    {
        let index = self.index();
        if index >= N {
            0
        } else {
            index
        }
    }

    /// Generate the next word (e.g. `u32`)
    // (Specified for every state, not only those with a valid read index: the code reads the buffer
    // at `index` only when `index < N`, and otherwise generates a new block first.)
    #[inline]
    pub fn next_word(&mut self) -> (r: u32)
        requires
            2 <= N <= u32::MAX,
        ensures
            final(self).wf(),
            (final(self).view(), r) == Self::step_view(old(self).view()),
    {
        let mut index = self.index();
        if index >= N {
            self.core.generate(&mut self.results);
            index = 0;
        }
        let value = self.results[index];
        self.set_index(index + 1);
        proof {
            assert(self.view().0 =~= Self::step_view(old(self).view()).0.0);
        }
        value
    }

    /// Generate a `u64` from two `u32` words
    // (Specified for every state, as `next_word`.)
    #[inline]
    pub fn next_u64_from_u32(&mut self) -> (r: u64)
        requires
            2 <= N <= u32::MAX,
        ensures
            final(self).wf(),
            ({
                let s = Self::steps_view(old(self).view(), 2);
                &&& final(self).view() == s.0
                &&& r == crate::simd::join(s.1[0], s.1[1])
            }),
    {
        let index = self.index();
        let mut new_index;
        let (mut lo, mut hi);
        if index < N - 1 {
            lo = self.results[index];
            hi = self.results[index + 1];
            new_index = index + 2;
        } else {
            lo = self.results[N - 1];
            self.core.generate(&mut self.results);
            hi = self.results[0];
            new_index = 1;
            if index >= N {
                lo = hi;
                hi = self.results[1];
                new_index = 2;
            }
        }
        self.set_index(new_index);
        proof {
            let v = old(self).view();
            let s1 = Self::step_view(v);
            let s2 = Self::step_view(s1.0);
            assert(Self::steps_view(v, 1) == (s1.0, seq![s1.1])) by {
                assert(Self::steps_view(v, 0) == (v, Seq::<u32>::empty()));
                assert(seq![s1.1] =~= Seq::<u32>::empty().push(s1.1));
            }
            assert(Self::steps_view(v, 2) == (s2.0, seq![s1.1, s2.1])) by {
                assert(seq![s1.1, s2.1] =~= seq![s1.1].push(s2.1));
            }
            assert(self.view().0 =~= s2.0.0);
            assert(((hi as u64) << 32u64) | (lo as u64) == (lo as u64) | ((hi as u64) << 32u64))
                by (bit_vector);
        }
        (u64::from(hi) << 32) | u64::from(lo)
    }

    /// Fill `dest`
    // (Requires a valid read index: with an index outside `1..=N` and an empty `dest`, the final
    // `set_index(index)` fails its `debug_assert!`, a panic in debug builds.)
    #[inline]
    pub fn fill_bytes(&mut self, dest: &mut [u8])
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(dest)@.len() == old(dest)@.len(),
            ({
                let s = Self::steps_view(old(self).view(), ((old(dest)@.len() + 3) / 4) as nat);
                &&& final(self).view() == s.0
                &&& final(dest)@ == crate::simd::le_bytes(s.1).take(old(dest)@.len() as int)
            }),
    {
        let ghost v0 = self.view();
        let ghost len = dest@.len();
        let ghost m = ((len + 3) / 4) as nat;
        let mut read_len = 0;
        let mut index = self.index();
        proof {
            assert(self.view().0.update(0, index as u32) =~= self.view().0);
            assert(Self::steps_view(v0, 0) == (v0, Seq::<u32>::empty()));
            assert(dest@.subrange(0, 0) =~= crate::simd::le_bytes(Seq::<u32>::empty()));
            if len == 0 {
                assert(dest@ =~= crate::simd::le_bytes(Self::steps_view(v0, m).1).take(len as int));
            }
        }
        while read_len < dest.len()
            invariant_except_break
                (self.view().0.update(0, index as u32), self.core) == Self::steps_view(
                    v0,
                    (read_len / 4) as nat,
                ).0,
            invariant
                Self::wf_view(v0),
                m == ((len + 3) / 4) as nat,
                dest@.len() == len,
                read_len % 4 == 0,
                read_len <= len,
                1 <= index <= N,
                dest@.subrange(0, read_len as int) == crate::simd::le_bytes(
                    Self::steps_view(v0, (read_len / 4) as nat).1,
                ),
                read_len == len ==> m == read_len / 4,
                read_len == len ==> dest@ == crate::simd::le_bytes(Self::steps_view(v0, m).1).take(
                    len as int,
                ),
            ensures
                1 <= index <= N,
                dest@.len() == len,
                (self.view().0.update(0, index as u32), self.core) == Self::steps_view(v0, m).0,
                dest@ == crate::simd::le_bytes(Self::steps_view(v0, m).1).take(len as int),
            decreases len - read_len,
        {
            let ghost k0 = (read_len / 4) as nat;
            proof {
                Self::lemma_steps_wf(v0, k0);
            }
            if index >= N {
                self.core.generate(&mut self.results);
                index = 0;
            }
            let ghost r0 = read_len;
            let ghost i0 = index;
            // Copy whole words while `dest` has room for one and the buffer has words left.
            // (`rand_core`: the `zip` of `dest[read_len..].chunks_exact_mut(size)` and
            // `self.results[index..].iter()`; `size` is `size_of::<u32>()`, 4.)
            let size = 4;
            while index < N && dest.len() - read_len >= size
                invariant
                    Self::wf_view(v0),
                    m == ((len + 3) / 4) as nat,
                    size == 4,
                    dest@.len() == len,
                    read_len % 4 == 0,
                    read_len <= len,
                    index <= N,
                    read_len / 4 >= k0,
                    i0 <= index,
                    read_len - r0 == 4 * (index - i0),
                    i0 < N,
                    index == 0 ==> read_len / 4 == k0,
                    index == 0 ==> ({
                        let p = Self::steps_view(v0, k0).0;
                        &&& Self::view_index(p) >= N
                        &&& self.view().0 == Self::gen_output(p.1)
                        &&& self.core == Self::gen_next(p.1)
                    }),
                    index >= 1 ==> (self.view().0.update(0, index as u32), self.core)
                        == Self::steps_view(v0, (read_len / 4) as nat).0,
                    dest@.subrange(0, read_len as int) == crate::simd::le_bytes(
                        Self::steps_view(v0, (read_len / 4) as nat).1,
                    ),
                decreases len - read_len,
            {
                let ghost k = (read_len / 4) as nat;
                let ghost p = Self::steps_view(v0, k);
                proof {
                    Self::lemma_steps_wf(v0, k);
                    let s = Self::step_view(p.0);
                    if index >= 1 {
                        assert(s.0.0 =~= self.view().0.update(0, (index + 1) as u32));
                    } else {
                        assert(s.0.0 =~= self.view().0.update(0, 1u32));
                    }
                }
                let bytes = u32_to_le_bytes(self.results[index]);
                dest[read_len..read_len + size].copy_from_slice(&bytes);
                index += 1;
                read_len += size;
                proof {
                    lemma_le_bytes_push(p.1, Self::step_view(p.0).1);
                    assert(((read_len / 4) as nat) == k + 1);
                    assert(dest@.subrange(0, read_len as int) =~= dest@.subrange(
                        0,
                        read_len - 4,
                    ) + bytes@);
                }
            }
            if index < N {
                // Fewer than `size` bytes of `dest` are left: they take the first bytes of the
                // next word. (`rand_core`: `src.next()` is `Some`.)
                let ghost k = (read_len / 4) as nat;
                let ghost p = Self::steps_view(v0, k);
                proof {
                    Self::lemma_steps_wf(v0, k);
                    let s = Self::step_view(p.0);
                    if index >= 1 {
                        assert(s.0.0 =~= self.view().0.update(0, (index + 1) as u32));
                    } else {
                        assert(s.0.0 =~= self.view().0.update(0, 1u32));
                    }
                }
                let n = dest.len() - read_len;
                proof {
                    assert(read_len == 4 * k);
                    assert(n < 4);
                    assert(len == read_len + n);
                }
                if n > 0 {
                    let bytes = u32_to_le_bytes(self.results[index]);
                    dest[read_len..].copy_from_slice(&bytes[..n]);
                    index += 1;
                    debug_assert_eq!(read_len + n, dest.len());
                    proof {
                        lemma_le_bytes_push(p.1, Self::step_view(p.0).1);
                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                            (len + 3) as int,
                            4,
                            (k + 1) as int,
                            n - 1,
                        );
                        assert(m == k + 1);
                        assert(dest@ =~= crate::simd::le_bytes(Self::steps_view(v0, m).1).take(len as int));
                    }
                } else {
                    proof {
                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                            (len + 3) as int,
                            4,
                            k as int,
                            3,
                        );
                        assert(m == k);
                        assert(dest@ =~= crate::simd::le_bytes(Self::steps_view(v0, m).1).take(len as int));
                    }
                }
                break;
            }
            proof {
                if read_len == len {
                    let k = (read_len / 4) as nat;
                    Self::lemma_steps_wf(v0, k);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                        (len + 3) as int,
                        4,
                        k as int,
                        3,
                    );
                    assert(m == k);
                    assert(dest@ =~= dest@.subrange(0, read_len as int));
                    assert(dest@ =~= crate::simd::le_bytes(Self::steps_view(v0, m).1).take(
                        len as int,
                    ));
                }
            }
        }
        proof {
            Self::lemma_steps_wf(v0, m);
        }
        self.set_index(index);
    }
}

} // verus!
