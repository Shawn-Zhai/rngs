// Proofs and modeling choices for `compare_specs.py verus_fixed/ verus_human_writtent_spec/`.
//
// The developer's specification keeps rand_core's `BlockRng` and reads its private state through
// two uninterpreted functions (`verus_human_writtent_spec/src/external_specs.rs`). The verified
// crate uses its own verified copy of rand_core 0.10.1's `BlockRng` (`verus_fixed/src/block.rs`),
// with the same fields: `core`, and `results`, whose word 0 is the read index. The two choices
// below say that the copy stands for rand_core's type, and what the two functions return for it.

// @type rand_core::block::BlockRng crate::block::BlockRng

// @interpret spec_core
spec fn spec_core<G: Generator<Output = [u32; 64]>>(b: &BlockRng<G>) -> G {
    b.core
}

// @interpret spec_results
spec fn spec_results<G: Generator<Output = [u32; 64]>>(b: &BlockRng<G>) -> Seq<u32> {
    b.results@
}

// The developer's `ChaCha` has rows `[u32; 4]` (it replaces ppv-lite86's vectors with arrays);
// the verified crate keeps ppv-lite86's `vec128_storage`, whose words are the field `d: [u32; 4]`.
// @view crate::simd::vec128_storage: Seq<u32> = self.d@

// ---------------------------------------------------------------------------------- lemmas
//
// The gold definitions of the RNGs' state (`wf`, `cursor`, `spec_seed`, ...) and the verified
// crate's are different texts for the same things. These lemmas prove them equal, from the
// definitions only (the verified crate's are visible in the scratch copy).

// The gold accessors of a ChaCha state (through `@view`) are the verified ones.
proof fn lemma_gold_chacha(st: crate::guts::ChaCha)
    ensures
        st.gold_spec_seed() == st.spec_seed(),
        st.gold_spec_counter() == st.spec_counter(),
        st.gold_spec_nonce() == st.spec_nonce(),
{
    assert(st.gold_spec_seed() =~= st.spec_seed());
}

// The gold buffer invariant (the unread words are the gold `wide` output of the four blocks
// before the counter) is the verified one (they are the keystream words at those positions).
proof fn lemma_gold_buf(buf: Seq<u32>, st: crate::guts::ChaCha, dr: nat)
    requires
        buf.len() == 64,
        1 <= buf[0] <= 64,
    ensures
        crate::chacha::buf_inv(buf, st, dr) <==> forall|j: int| buf[0] as int <= j < 64 ==> #[trigger] buf[j]
            == crate::reference::wide(
            st.spec_seed(),
            st.spec_nonce(),
            crate::reference::counter_add(st.spec_counter(), -4),
            dr,
        )[j],
{
    hide(crate::guts::ChaCha::keystream4);
    hide(crate::reference::wide);
    reveal(crate::chacha::buf_inv);
    let prev = crate::guts::ChaCha {
        b: st.b,
        c: st.c,
        d: crate::simd::vec128_storage {
            d: [
                crate::simd::lo(st.block_pos().wrapping_sub(4)),
                crate::simd::hi(st.block_pos().wrapping_sub(4)),
                st.d.d[2],
                st.d.d[3],
            ],
        },
    };
    crate::equiv::lemma_spec_counter_nonce(st);
    crate::equiv::lemma_spec_counter_nonce(prev);
    crate::simd::lemma_join_split(st.block_pos().wrapping_sub(4));
    crate::simd::lemma_split_join(st.d.d[2], st.d.d[3]);
    assert(prev.key() =~= st.key());
    assert(prev.spec_seed() =~= st.spec_seed());
    assert(prev.spec_counter() == crate::reference::counter_add(st.spec_counter(), -4));
    crate::equiv::lemma_wide(prev, dr);
    crate::chacha::lemma_keystream4(prev, dr);
    let w = crate::reference::wide(
        st.spec_seed(),
        st.spec_nonce(),
        crate::reference::counter_add(st.spec_counter(), -4),
        dr,
    );
    assert(w == prev.keystream4(dr));
    assert forall|j: int| buf[0] as int <= j < 64 implies w[j] == crate::chacha::keystream_word(
        st.key(),
        st.nonce(),
        dr,
        st.block_pos().wrapping_sub(4) as int * 16 + j,
    ) by {
        assert(prev.keystream4(dr)[j] == crate::chacha::keystream_word(
            prev.key(),
            prev.nonce(),
            dr,
            prev.block_pos() as int * 16 + j,
        ));
    }
}

// The gold state functions of a ChaCha20Rng are the verified ones.
proof fn lemma_rng20(x: crate::chacha::ChaCha20Rng)
    ensures
        x.gold_spec_seed() == x.spec_seed(),
        x.gold_spec_stream() == x.spec_stream(),
        x.gold_cursor() == x.cursor(),
        x.gold_index_ok() == x.index_ok(),
        x.gold_wf() == x.wf(),
        x.seed() == x.spec_seed(),
        x.stream() == x.spec_stream(),
        x.index_ok() ==> x.word_pos() == x.spec_word_pos(),
{
    lemma_gold_chacha(x.rng.core.state);
    lemma_rng_accessors(x.rng.results@, x.rng.core.state);
    if x.index_ok() {
        lemma_gold_buf(x.rng.results@, x.rng.core.state, 10nat);
    }
}

// The gold state functions of a ChaCha12Rng are the verified ones.
proof fn lemma_rng12(x: crate::chacha::ChaCha12Rng)
    ensures
        x.gold_spec_seed() == x.spec_seed(),
        x.gold_spec_stream() == x.spec_stream(),
        x.gold_cursor() == x.cursor(),
        x.gold_index_ok() == x.index_ok(),
        x.gold_wf() == x.wf(),
        x.seed() == x.spec_seed(),
        x.stream() == x.spec_stream(),
        x.index_ok() ==> x.word_pos() == x.spec_word_pos(),
{
    lemma_gold_chacha(x.rng.core.state);
    lemma_rng_accessors(x.rng.results@, x.rng.core.state);
    if x.index_ok() {
        lemma_gold_buf(x.rng.results@, x.rng.core.state, 6nat);
    }
}

// The gold state functions of a ChaCha8Rng are the verified ones.
proof fn lemma_rng8(x: crate::chacha::ChaCha8Rng)
    ensures
        x.gold_spec_seed() == x.spec_seed(),
        x.gold_spec_stream() == x.spec_stream(),
        x.gold_cursor() == x.cursor(),
        x.gold_index_ok() == x.index_ok(),
        x.gold_wf() == x.wf(),
        x.seed() == x.spec_seed(),
        x.stream() == x.spec_stream(),
        x.index_ok() ==> x.word_pos() == x.spec_word_pos(),
{
    lemma_gold_chacha(x.rng.core.state);
    lemma_rng_accessors(x.rng.results@, x.rng.core.state);
    if x.index_ok() {
        lemma_gold_buf(x.rng.results@, x.rng.core.state, 4nat);
    }
}

// Claude's accessors of a generator (`seed`, `stream`, `word_pos`: what `get_seed`, `get_stream`
// and `get_word_pos` return) are the developer's (`spec_seed`, `spec_stream`, `spec_word_pos`).
proof fn lemma_rng_accessors(buf: Seq<u32>, st: crate::guts::ChaCha)
    ensures
        crate::simd::le_bytes(st.b_words()) + crate::simd::le_bytes(st.c_words()) == st.spec_seed(),
        st.nonce() == st.spec_nonce(),
        1 <= buf[0] <= 64 ==> crate::chacha::word_pos_of(buf, st) == crate::reference::raw_pos(
            crate::chacha::chacha_cursor(buf, st).0,
            crate::chacha::chacha_cursor(buf, st).1,
        ),
{
    crate::equiv::lemma_spec_seed(st);
    crate::equiv::lemma_spec_counter_nonce(st);
    if 1 <= buf[0] <= 64 {
        crate::chacha::lemma_raw_pos(buf, st);
    }
}

// Positions modulo the period: the developer's `canonical_pos` and Claude's `word_pos_modulus`.
proof fn lemma_gold_pos(a: int, b: int, n: int)
    requires
        a % crate::reference::period() == (b % crate::reference::period() + n)
            % crate::reference::period(),
    ensures
        a % crate::chacha::word_pos_modulus() == (b + n) % crate::chacha::word_pos_modulus(),
{
    let m = crate::reference::period();
    vstd::arithmetic::div_mod::lemma_add_mod_noop(b, n, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(b % m, n, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(b, m);
}

// A ChaCha20Rng after `n` words of output (the developer's `advance`): Claude's position, seed,
// stream and outputs.
proof fn lemma_rng20_next(pre: crate::chacha::ChaCha20Rng, post: crate::chacha::ChaCha20Rng, n: int, m: nat)
    requires
        pre.wf(),
        pre.advance(&post, n),
    ensures
        post.wf(),
        post.word_pos() % crate::chacha::word_pos_modulus() == (pre.word_pos() + n)
            % crate::chacha::word_pos_modulus(),
        post.seed() == pre.seed(),
        post.stream() == pre.stream(),
        pre.next_word_spec() == pre.output_word(0),
        pre.next_u64_spec() == crate::simd::join(pre.output_word(0), pre.output_word(1)),
        pre.bytes_spec(m) == crate::simd::le_bytes(pre.output_words(((m + 3) / 4) as nat)).take(
            m as int,
        ),
{
    pre.lemma_wf_index_ok();
    post.lemma_wf_index_ok();
    pre.lemma_dev_output(m);
    lemma_rng20(pre);
    lemma_rng20(post);
    lemma_gold_pos(post.spec_word_pos(), pre.spec_word_pos(), n);
}

// A ChaCha12Rng after `n` words of output (the developer's `advance`): Claude's position, seed,
// stream and outputs.
proof fn lemma_rng12_next(pre: crate::chacha::ChaCha12Rng, post: crate::chacha::ChaCha12Rng, n: int, m: nat)
    requires
        pre.wf(),
        pre.advance(&post, n),
    ensures
        post.wf(),
        post.word_pos() % crate::chacha::word_pos_modulus() == (pre.word_pos() + n)
            % crate::chacha::word_pos_modulus(),
        post.seed() == pre.seed(),
        post.stream() == pre.stream(),
        pre.next_word_spec() == pre.output_word(0),
        pre.next_u64_spec() == crate::simd::join(pre.output_word(0), pre.output_word(1)),
        pre.bytes_spec(m) == crate::simd::le_bytes(pre.output_words(((m + 3) / 4) as nat)).take(
            m as int,
        ),
{
    pre.lemma_wf_index_ok();
    post.lemma_wf_index_ok();
    pre.lemma_dev_output(m);
    lemma_rng12(pre);
    lemma_rng12(post);
    lemma_gold_pos(post.spec_word_pos(), pre.spec_word_pos(), n);
}

// A ChaCha8Rng after `n` words of output (the developer's `advance`): Claude's position, seed,
// stream and outputs.
proof fn lemma_rng8_next(pre: crate::chacha::ChaCha8Rng, post: crate::chacha::ChaCha8Rng, n: int, m: nat)
    requires
        pre.wf(),
        pre.advance(&post, n),
    ensures
        post.wf(),
        post.word_pos() % crate::chacha::word_pos_modulus() == (pre.word_pos() + n)
            % crate::chacha::word_pos_modulus(),
        post.seed() == pre.seed(),
        post.stream() == pre.stream(),
        pre.next_word_spec() == pre.output_word(0),
        pre.next_u64_spec() == crate::simd::join(pre.output_word(0), pre.output_word(1)),
        pre.bytes_spec(m) == crate::simd::le_bytes(pre.output_words(((m + 3) / 4) as nat)).take(
            m as int,
        ),
{
    pre.lemma_wf_index_ok();
    post.lemma_wf_index_ok();
    pre.lemma_dev_output(m);
    lemma_rng8(pre);
    lemma_rng8(post);
    lemma_gold_pos(post.spec_word_pos(), pre.spec_word_pos(), n);
}

// ------------------------------------------------------------------------- ChaCha states
//
// The developer specifies a ChaCha state by its seed, block counter and stream (`spec_seed`,
// `spec_counter`, `spec_nonce`); Claude, by its words. Each determines the other.

// A state with the given rows (of four words each).
spec fn gold_state(b: Seq<u32>, c: Seq<u32>, d: Seq<u32>) -> crate::guts::ChaCha {
    crate::guts::ChaCha {
        b: crate::simd::vec128_storage { d: [b[0], b[1], b[2], b[3]] },
        c: crate::simd::vec128_storage { d: [c[0], c[1], c[2], c[3]] },
        d: crate::simd::vec128_storage { d: [d[0], d[1], d[2], d[3]] },
    }
}

proof fn lemma_gold_state(b: Seq<u32>, c: Seq<u32>, d: Seq<u32>)
    requires
        b.len() == 4,
        c.len() == 4,
        d.len() == 4,
    ensures
        gold_state(b, c, d).b.d@ == b,
        gold_state(b, c, d).c.d@ == c,
        gold_state(b, c, d).d.d@ == d,
{
    assert(gold_state(b, c, d).b.d@ =~= b);
    assert(gold_state(b, c, d).c.d@ =~= c);
    assert(gold_state(b, c, d).d.d@ =~= d);
}

// Two states with the same seed, block counter and stream are equal.
proof fn lemma_gold_state_eq(s1: crate::guts::ChaCha, s2: crate::guts::ChaCha)
    requires
        s1.spec_seed() == s2.spec_seed(),
        s1.spec_counter() == s2.spec_counter(),
        s1.spec_nonce() == s2.spec_nonce(),
    ensures
        s1 == s2,
{
    crate::equiv::lemma_same_iff(s1, s2);
    assert(s1.b.d =~= s2.b.d);
    assert(s1.c.d =~= s2.c.d);
    assert(s1.d.d =~= s2.d.d);
}

// The words of a state, from its seed, block counter and stream.
proof fn lemma_gold_words(st: crate::guts::ChaCha)
    ensures
        st.b.d@ == crate::simd::le_words(st.spec_seed().subrange(0, 16)),
        st.c.d@ == crate::simd::le_words(st.spec_seed().subrange(16, 32)),
        st.d.d@ == seq![
            crate::simd::lo(st.spec_counter()),
            crate::simd::hi(st.spec_counter()),
            crate::simd::lo(st.spec_nonce()),
            crate::simd::hi(st.spec_nonce()),
        ],
{
    let b = st.b.d@;
    let c = st.c.d@;
    crate::equiv::lemma_spec_seed(st);
    crate::equiv::lemma_spec_counter_nonce(st);
    crate::simd::lemma_split_join(st.d.d@[0], st.d.d@[1]);
    crate::simd::lemma_split_join(st.d.d@[2], st.d.d@[3]);
    assert(st.spec_seed().subrange(0, 16) =~= crate::simd::le_bytes(b));
    assert(st.spec_seed().subrange(16, 32) =~= crate::simd::le_bytes(c));
    assert forall|k: int| 0 <= k < 4 implies crate::simd::le_word(crate::simd::le_bytes(b), k)
        == #[trigger] b[k] by {
        crate::equiv::lemma_le32_le_bytes(b, k);
        crate::equiv::lemma_le32_le_word(crate::simd::le_bytes(b), k);
    }
    assert forall|k: int| 0 <= k < 4 implies crate::simd::le_word(crate::simd::le_bytes(c), k)
        == #[trigger] c[k] by {
        crate::equiv::lemma_le32_le_bytes(c, k);
        crate::equiv::lemma_le32_le_word(crate::simd::le_bytes(c), k);
    }
    assert(crate::simd::le_words(crate::simd::le_bytes(b)) =~= b);
    assert(crate::simd::le_words(crate::simd::le_bytes(c)) =~= c);
    assert(st.d.d@ =~= seq![
        crate::simd::lo(st.spec_counter()),
        crate::simd::hi(st.spec_counter()),
        crate::simd::lo(st.spec_nonce()),
        crate::simd::hi(st.spec_nonce()),
    ]);
}

proof fn lemma_gold_zero()
    ensures
        crate::simd::lo(0) == 0,
        crate::simd::hi(0) == 0,
{
    assert(0u64 as u32 == 0u32 && (0u64 >> 32u64) as u32 == 0u32) by (bit_vector);
}

// A state with the seed, block counter and stream of `ChaCha::new(key, nonce)` has its words.
proof fn lemma_gold_new(key: Seq<u8>, nonce: Seq<u8>, st: crate::guts::ChaCha)
    requires
        key.len() == 32,
        nonce.len() >= 8,
        st.spec_seed() == key,
        st.spec_counter() == if nonce.len() == 12 {
            (crate::reference::le32(nonce, 0) as u64) << 32u32
        } else {
            0u64
        },
        st.spec_nonce() == crate::reference::le64(nonce, nonce.len() as int - 8),
    ensures
        st.b.d@ == crate::simd::le_words(key.subrange(0, 16)),
        st.c.d@ == crate::simd::le_words(key.subrange(16, 32)),
        st.d.d@ == crate::equiv::new_d_words(nonce),
{
    let e = gold_state(
        crate::simd::le_words(key.subrange(0, 16)),
        crate::simd::le_words(key.subrange(16, 32)),
        crate::equiv::new_d_words(nonce),
    );
    lemma_gold_state(
        crate::simd::le_words(key.subrange(0, 16)),
        crate::simd::le_words(key.subrange(16, 32)),
        crate::equiv::new_d_words(nonce),
    );
    crate::equiv::lemma_new(key, nonce);
    assert(e.spec_seed() == key);
    assert(e.spec_counter() == st.spec_counter());
    assert(e.spec_nonce() == st.spec_nonce());
    lemma_gold_state_eq(st, e);
}

// A state with the seed, block counter and stream of `init_chacha_x` is the one Claude specifies.
proof fn lemma_gold_xchacha(key: Seq<u8>, nonce: Seq<u8>, rounds: nat, st: crate::guts::ChaCha)
    requires
        key.len() == 32,
        nonce.len() == 24,
        st.spec_seed() == crate::reference::xchacha_seed(key, nonce, rounds),
        st.spec_counter() == 0,
        st.spec_nonce() == crate::reference::le64(nonce, 16),
    ensures
        crate::guts::xchacha_state_ok(key, nonce, rounds, st),
{
    hide(crate::reference::xchacha_seed);
    hide(crate::guts::double_rounds);
    let h = crate::guts::double_rounds(
        crate::guts::chacha_constants() + crate::simd::le_words(key) + crate::simd::le_words(
            nonce.subrange(0, 16),
        ),
        rounds,
    );
    crate::equiv::lemma_double_rounds_len(
        crate::guts::chacha_constants() + crate::simd::le_words(key) + crate::simd::le_words(
            nonce.subrange(0, 16),
        ),
        rounds,
    );
    let d = seq![0u32, 0u32, crate::simd::le_word(nonce, 4), crate::simd::le_word(nonce, 5)];
    let e = gold_state(h.subrange(0, 4), h.subrange(12, 16), d);
    lemma_gold_state(h.subrange(0, 4), h.subrange(12, 16), d);
    assert(crate::guts::xchacha_state_ok(key, nonce, rounds, e));
    crate::equiv::lemma_xchacha(key, nonce, rounds);
    lemma_gold_state_eq(st, e);
}

// The state after `refill4`: the developer's seed, stream and counter.
proof fn lemma_gold_advanced4(st: crate::guts::ChaCha)
    ensures
        st.advanced4().spec_seed() == st.spec_seed(),
        st.advanced4().spec_nonce() == st.spec_nonce(),
        st.advanced4().spec_counter() == crate::reference::counter_add(st.spec_counter(), 4),
{
    crate::equiv::lemma_spec_counter_nonce(st);
    crate::equiv::lemma_spec_counter_nonce(st.advanced4());
    crate::simd::lemma_join_split(st.block_pos().wrapping_add(4));
    crate::equiv::lemma_counter_add(st.spec_counter(), 4);
    assert(st.advanced4().spec_seed() =~= st.spec_seed());
}

// ------------------------------------------------------------------------------------ hints
//
// Each obligation about a generator's state relates the gold state functions to the verified
// ones, before the call (the state `old(slf)`) and after it (the state `final(slf)`).

// @hint claude_implies_gold__ChaCha20Rng__TryRng__try_next_u32 before
proof { lemma_rng20(*slf); }
// @hint claude_implies_gold__ChaCha20Rng__TryRng__try_next_u32 after
proof { lemma_rng20(*slf); }

// @hint gold_implies_claude__ChaCha20Rng__TryRng__try_next_u32 before
proof { lemma_rng20(*slf); }
// @hint gold_implies_claude__ChaCha20Rng__TryRng__try_next_u32 after
proof { lemma_rng20(*slf); if pre.wf() { lemma_rng20_next(pre, *slf, 1, 0); } }

// @hint claude_implies_gold__ChaCha20Rng__TryRng__try_next_u64 before
proof { lemma_rng20(*slf); }
// @hint claude_implies_gold__ChaCha20Rng__TryRng__try_next_u64 after
proof { lemma_rng20(*slf); }

// @hint gold_implies_claude__ChaCha20Rng__TryRng__try_next_u64 before
proof { lemma_rng20(*slf); }
// @hint gold_implies_claude__ChaCha20Rng__TryRng__try_next_u64 after
proof { lemma_rng20(*slf); if pre.wf() { lemma_rng20_next(pre, *slf, 2, 0); } }

// @hint claude_implies_gold__ChaCha20Rng__TryRng__try_fill_bytes before
proof { lemma_rng20(*slf); }
// @hint claude_implies_gold__ChaCha20Rng__TryRng__try_fill_bytes after
proof { lemma_rng20(*slf); }

// @hint gold_implies_claude__ChaCha20Rng__TryRng__try_fill_bytes before
proof { lemma_rng20(*slf); }
// @hint gold_implies_claude__ChaCha20Rng__TryRng__try_fill_bytes after
proof { lemma_rng20(*slf); if pre.wf() { lemma_rng20_next(pre, *slf, crate::reference::words_for_bytes(old(bytes)@.len() as int), old(bytes)@.len()); } }

// @hint claude_implies_gold__ChaCha20Rng__set_word_pos before
proof { lemma_rng20(*slf); }
// @hint claude_implies_gold__ChaCha20Rng__set_word_pos after
proof { lemma_rng20(*slf); }

// @hint gold_implies_claude__ChaCha20Rng__set_word_pos before
proof { lemma_rng20(*slf); }
// @hint gold_implies_claude__ChaCha20Rng__set_word_pos after
proof { lemma_rng20(*slf); }

// @hint claude_implies_gold__ChaCha20Rng__set_stream before
proof { lemma_rng20(*slf); }
// @hint claude_implies_gold__ChaCha20Rng__set_stream after
proof { lemma_rng20(*slf); }

// @hint gold_implies_claude__ChaCha20Rng__set_stream before
proof { lemma_rng20(*slf); }
// @hint gold_implies_claude__ChaCha20Rng__set_stream after
proof { lemma_rng20(*slf); }

// @hint claude_implies_gold__ChaCha12Rng__TryRng__try_next_u32 before
proof { lemma_rng12(*slf); }
// @hint claude_implies_gold__ChaCha12Rng__TryRng__try_next_u32 after
proof { lemma_rng12(*slf); }

// @hint gold_implies_claude__ChaCha12Rng__TryRng__try_next_u32 before
proof { lemma_rng12(*slf); }
// @hint gold_implies_claude__ChaCha12Rng__TryRng__try_next_u32 after
proof { lemma_rng12(*slf); if pre.wf() { lemma_rng12_next(pre, *slf, 1, 0); } }

// @hint claude_implies_gold__ChaCha12Rng__TryRng__try_next_u64 before
proof { lemma_rng12(*slf); }
// @hint claude_implies_gold__ChaCha12Rng__TryRng__try_next_u64 after
proof { lemma_rng12(*slf); }

// @hint gold_implies_claude__ChaCha12Rng__TryRng__try_next_u64 before
proof { lemma_rng12(*slf); }
// @hint gold_implies_claude__ChaCha12Rng__TryRng__try_next_u64 after
proof { lemma_rng12(*slf); if pre.wf() { lemma_rng12_next(pre, *slf, 2, 0); } }

// @hint claude_implies_gold__ChaCha12Rng__TryRng__try_fill_bytes before
proof { lemma_rng12(*slf); }
// @hint claude_implies_gold__ChaCha12Rng__TryRng__try_fill_bytes after
proof { lemma_rng12(*slf); }

// @hint gold_implies_claude__ChaCha12Rng__TryRng__try_fill_bytes before
proof { lemma_rng12(*slf); }
// @hint gold_implies_claude__ChaCha12Rng__TryRng__try_fill_bytes after
proof { lemma_rng12(*slf); if pre.wf() { lemma_rng12_next(pre, *slf, crate::reference::words_for_bytes(old(bytes)@.len() as int), old(bytes)@.len()); } }

// @hint claude_implies_gold__ChaCha12Rng__set_word_pos before
proof { lemma_rng12(*slf); }
// @hint claude_implies_gold__ChaCha12Rng__set_word_pos after
proof { lemma_rng12(*slf); }

// @hint gold_implies_claude__ChaCha12Rng__set_word_pos before
proof { lemma_rng12(*slf); }
// @hint gold_implies_claude__ChaCha12Rng__set_word_pos after
proof { lemma_rng12(*slf); }

// @hint claude_implies_gold__ChaCha12Rng__set_stream before
proof { lemma_rng12(*slf); }
// @hint claude_implies_gold__ChaCha12Rng__set_stream after
proof { lemma_rng12(*slf); }

// @hint gold_implies_claude__ChaCha12Rng__set_stream before
proof { lemma_rng12(*slf); }
// @hint gold_implies_claude__ChaCha12Rng__set_stream after
proof { lemma_rng12(*slf); }

// @hint claude_implies_gold__ChaCha8Rng__TryRng__try_next_u32 before
proof { lemma_rng8(*slf); }
// @hint claude_implies_gold__ChaCha8Rng__TryRng__try_next_u32 after
proof { lemma_rng8(*slf); }

// @hint gold_implies_claude__ChaCha8Rng__TryRng__try_next_u32 before
proof { lemma_rng8(*slf); }
// @hint gold_implies_claude__ChaCha8Rng__TryRng__try_next_u32 after
proof { lemma_rng8(*slf); if pre.wf() { lemma_rng8_next(pre, *slf, 1, 0); } }

// @hint claude_implies_gold__ChaCha8Rng__TryRng__try_next_u64 before
proof { lemma_rng8(*slf); }
// @hint claude_implies_gold__ChaCha8Rng__TryRng__try_next_u64 after
proof { lemma_rng8(*slf); }

// @hint gold_implies_claude__ChaCha8Rng__TryRng__try_next_u64 before
proof { lemma_rng8(*slf); }
// @hint gold_implies_claude__ChaCha8Rng__TryRng__try_next_u64 after
proof { lemma_rng8(*slf); if pre.wf() { lemma_rng8_next(pre, *slf, 2, 0); } }

// @hint claude_implies_gold__ChaCha8Rng__TryRng__try_fill_bytes before
proof { lemma_rng8(*slf); }
// @hint claude_implies_gold__ChaCha8Rng__TryRng__try_fill_bytes after
proof { lemma_rng8(*slf); }

// @hint gold_implies_claude__ChaCha8Rng__TryRng__try_fill_bytes before
proof { lemma_rng8(*slf); }
// @hint gold_implies_claude__ChaCha8Rng__TryRng__try_fill_bytes after
proof { lemma_rng8(*slf); if pre.wf() { lemma_rng8_next(pre, *slf, crate::reference::words_for_bytes(old(bytes)@.len() as int), old(bytes)@.len()); } }

// @hint claude_implies_gold__ChaCha8Rng__set_word_pos before
proof { lemma_rng8(*slf); }
// @hint claude_implies_gold__ChaCha8Rng__set_word_pos after
proof { lemma_rng8(*slf); }

// @hint gold_implies_claude__ChaCha8Rng__set_word_pos before
proof { lemma_rng8(*slf); }
// @hint gold_implies_claude__ChaCha8Rng__set_word_pos after
proof { lemma_rng8(*slf); }

// @hint claude_implies_gold__ChaCha8Rng__set_stream before
proof { lemma_rng8(*slf); }
// @hint claude_implies_gold__ChaCha8Rng__set_stream after
proof { lemma_rng8(*slf); }

// @hint gold_implies_claude__ChaCha8Rng__set_stream before
proof { lemma_rng8(*slf); }
// @hint gold_implies_claude__ChaCha8Rng__set_stream after
proof { lemma_rng8(*slf); }

// @hint gold_implies_claude__get_seed after
proof { crate::equiv::lemma_spec_seed(*state); }

// @hint gold_implies_claude__ChaCha__get_seed after
proof { crate::equiv::lemma_spec_seed(*slf); }

// @hint gold_implies_claude__init_chacha after
proof { lemma_gold_chacha(ret); lemma_gold_new(key@, nonce@, ret); }

// @hint gold_implies_claude__ChaCha__new after
proof { lemma_gold_chacha(ret); lemma_gold_new(key@, nonce@, ret); }

// @hint gold_implies_claude__init_chacha_x after
proof { lemma_gold_chacha(ret); lemma_gold_xchacha(key@, nonce@, rounds as nat, ret); }

// @hint gold_implies_claude__set_stream_param after
proof {
    lemma_gold_chacha(*state);
    lemma_gold_chacha(*old(state));
    lemma_gold_words(*state);
    lemma_gold_words(*old(state));
    crate::simd::lemma_split_join(old(state).d.d@[0], old(state).d.d@[1]);
    crate::simd::lemma_split_join(old(state).d.d@[2], old(state).d.d@[3]);
    crate::equiv::lemma_spec_counter_nonce(*old(state));
    assert(state.b.d =~= old(state).b.d);
    assert(state.c.d =~= old(state).c.d);
    assert(state.d.d@ =~= old(state).d.d@.update(2 * param + 1, hi(value)).update(2 * param, lo(value)));
}

// @hint gold_implies_claude__ChaCha__set_block_pos after
proof {
    lemma_gold_chacha(*slf);
    lemma_gold_chacha(pre);
    lemma_gold_words(*slf);
    lemma_gold_words(pre);
}

// @hint gold_implies_claude__ChaCha__set_nonce after
proof {
    lemma_gold_chacha(*slf);
    lemma_gold_chacha(pre);
    lemma_gold_words(*slf);
    lemma_gold_words(pre);
}

// @hint gold_implies_claude__refill_wide after
proof {
    lemma_gold_chacha(*state);
    lemma_gold_chacha(*old(state));
    lemma_gold_advanced4(*old(state));
    crate::equiv::lemma_wide(*old(state), drounds as nat);
    lemma_gold_state_eq(*state, old(state).advanced4());
}

// @hint gold_implies_claude__ChaCha__refill4 after
proof {
    lemma_gold_chacha(*slf);
    lemma_gold_chacha(pre);
    lemma_gold_advanced4(pre);
    crate::equiv::lemma_wide(pre, drounds as nat);
    lemma_gold_state_eq(*slf, pre.advanced4());
}

// @hint gold_implies_claude__ChaCha20Core__SeedableRng__from_seed after
proof { lemma_gold_chacha(ret.state); lemma_gold_words(ret.state); lemma_gold_zero(); }

// @hint gold_implies_claude__ChaCha20Rng__SeedableRng__from_seed after
proof { lemma_rng20(ret); }

// @hint gold_implies_claude__ChaCha20Rng__From__from after
proof { lemma_rng20(ret); lemma_gold_chacha(core.state); lemma_gold_state_eq(ret.chacha(), core.chacha()); }

// @hint gold_implies_claude__ChaCha20Rng__get_seed after
proof { lemma_rng20(*slf); }

// @hint gold_implies_claude__ChaCha20Rng__get_word_pos before
proof { lemma_rng20(*slf); }

// @hint gold_implies_claude__ChaCha12Core__SeedableRng__from_seed after
proof { lemma_gold_chacha(ret.state); lemma_gold_words(ret.state); lemma_gold_zero(); }

// @hint gold_implies_claude__ChaCha12Rng__SeedableRng__from_seed after
proof { lemma_rng12(ret); }

// @hint gold_implies_claude__ChaCha12Rng__From__from after
proof { lemma_rng12(ret); lemma_gold_chacha(core.state); lemma_gold_state_eq(ret.chacha(), core.chacha()); }

// @hint gold_implies_claude__ChaCha12Rng__get_seed after
proof { lemma_rng12(*slf); }

// @hint gold_implies_claude__ChaCha12Rng__get_word_pos before
proof { lemma_rng12(*slf); }

// @hint gold_implies_claude__ChaCha8Core__SeedableRng__from_seed after
proof { lemma_gold_chacha(ret.state); lemma_gold_words(ret.state); lemma_gold_zero(); }

// @hint gold_implies_claude__ChaCha8Rng__SeedableRng__from_seed after
proof { lemma_rng8(ret); }

// @hint gold_implies_claude__ChaCha8Rng__From__from after
proof { lemma_rng8(ret); lemma_gold_chacha(core.state); lemma_gold_state_eq(ret.chacha(), core.chacha()); }

// @hint gold_implies_claude__ChaCha8Rng__get_seed after
proof { lemma_rng8(*slf); }

// @hint gold_implies_claude__ChaCha8Rng__get_word_pos before
proof { lemma_rng8(*slf); }

// ------------------------------------------------------------------------------------ notes
//
// Obligations that do not hold, and why.

// @note claude_implies_gold__ChaCha*Rng__TryRng__try_fill_bytes
// Claude's `try_fill_bytes` has a precondition, from its trusted specification of
// `rand_core::TryRng` (`src/trusted.rs`): `old(self).try_rng_inv()`, which is `index_ok` (read
// index in `1..=64`). The developer's contract has none. With that precondition assumed, the
// developer's postconditions follow from Claude's (checked by adding `assume(slf.index_ok())`
// before the call; without it, Verus runs out of resources looking for a proof of the
// precondition, which is the failure reported). Some assumption is needed: with an
// out-of-range read index and an empty `bytes`, `fill_bytes` fails a `debug_assert!`, so the
// developer's contract (`r == Ok(())` with no precondition) cannot be proved as stated
// (`verus_fixed/ISSUES.md`, D1). Every generator built through the API has `index_ok`.

// @note gold_implies_claude__ChaCha*Rng__TryRng__try_*
// Only `final(self).index_ok()` fails. Claude's contract ensures it for every state; the
// developer's says nothing about the final state unless `old(self).wf()`. Here Claude's
// contract is the stronger one.

// @note gold_implies_claude__ChaCha*Rng__get_word_pos
// The developer's `get_word_pos` requires `self.index_ok()`. Claude's has no precondition and
// ensures `r == self.word_pos()` for every state, plus the developer's clause when `index_ok`.
// Here Claude's contract is the stronger one.

// @note gold_implies_claude__ChaCha*Rng__set_word_pos
// The developer's `set_word_pos` requires `old(self).index_ok()`. Claude's has no precondition
// (the function overwrites the read index). With the precondition, the postconditions are
// proved. Here Claude's contract is the stronger one.

// @note gold_implies_claude__ChaCha*Rng__PartialEq__eq
// Claude's `eq` is specified for every pair of generators (equal seed, stream and `get_word_pos`);
// the developer's only when both have `index_ok`. Here Claude's contract is the stronger one.

// @note *__round
// The developer's specification replaces ppv-lite86's vector types with `[u32; 4]`
// (`State<[u32; 4]>`); the verified crate keeps the generic `State<V>`, so the signatures differ
// and the contracts are not compared. `round` is crate-private; its callers `refill_wide` (via
// `refill_wide_impl`) and `init_chacha_x` (via `refill_narrow_rounds`) are compared and proved
// in both directions.

// @note *__diagonalize
// The developer's specification replaces ppv-lite86's vector types with `[u32; 4]`
// (`State<[u32; 4]>`); the verified crate keeps the generic `State<V>`, so the signatures differ
// and the contracts are not compared. `diagonalize` is crate-private; its callers `refill_wide`
// (via `refill_wide_impl`) and `init_chacha_x` (via `refill_narrow_rounds`) are compared and
// proved in both directions.

// @note *__undiagonalize
// The developer's specification replaces ppv-lite86's vector types with `[u32; 4]`
// (`State<[u32; 4]>`); the verified crate keeps the generic `State<V>`, so the signatures differ
// and the contracts are not compared. `undiagonalize` is crate-private; its callers
// `refill_wide` (via `refill_wide_impl`) and `init_chacha_x` (via `refill_narrow_rounds`) are
// compared and proved in both directions.

// @note *__add_pos
// The developer's specification drops ppv-lite86's `Machine` parameter and uses `[u32; 4]` for
// `Mach::u32x4`, so the signatures differ and the contracts are not compared. `add_pos` is
// crate-private; its caller `refill_wide` (via `refill_wide_impl`) is compared and proved in both
// directions.

// @note *__d0123
// The developer's specification drops ppv-lite86's `Machine` parameter and uses `[[u32; 4]; 4]`
// for `Mach::u32x4x4`, so the signatures differ and the contracts are not compared. `d0123` is
// crate-private; its caller `refill_wide` (via `refill_wide_impl`) is compared and proved in both
// directions.

// @note *__refill_wide_impl
// The developer's specification drops ppv-lite86's `Machine` parameter, so the signatures differ
// and the contracts are not compared. `refill_wide_impl` is crate-private; its caller
// `refill_wide` is compared and proved in both directions.

// @note *__refill_narrow_rounds
// The developer's specification returns `State<[u32; 4]>`; the verified crate returns
// `State<vec128_storage>` (ppv-lite86's storage type), so the signatures differ and the contracts
// are not compared. `refill_narrow_rounds` is crate-private; its caller `init_chacha_x` is
// compared and proved in both directions.
