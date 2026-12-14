//! Differential test of the original crate and the verified copy (see VERIFICATION.md).
//!
//! Runs the same pseudo-random sequences of calls to every public method of `ChaCha20Rng`,
//! `ChaCha12Rng` and `ChaCha8Rng`, and prints one digest of all results per sequence. This file is
//! built twice, against the original crate (`original/`) and against the verified copy
//! (`verified/`), and the two outputs are compared. It ends with the reproductions of issues 1 and 6
//! in ISSUES.md.

use rand_chacha::{ChaCha8Rng, ChaCha12Rng, ChaCha20Rng};
use rand_core::{Rng, SeedableRng};

/// SplitMix64, to generate the test cases.
struct Gen(u64);

impl Gen {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// FNV-1a digest of the results.
struct Digest(u64);

impl Digest {
    fn add(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 = (self.0 ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3);
        }
    }
}

macro_rules! run {
    ($Rng:ty, $name:expr, $cases:expr, $calls:expr, $total:ident) => {{
        let mut g = Gen($cases as u64);
        for case in 0..$cases {
            let mut seed = [0u8; 32];
            for b in seed.iter_mut() {
                *b = g.next() as u8;
            }
            let mut rng = <$Rng>::from_seed(seed);
            let mut d = Digest(0xcbf2_9ce4_8422_2325);
            for _ in 0..$calls {
                $total += 1;
                match g.next() % 10 {
                    0 => d.add(&rng.next_u32().to_le_bytes()),
                    1 => d.add(&rng.next_u64().to_le_bytes()),
                    2 => {
                        let mut buf = vec![0u8; (g.next() % 300) as usize];
                        rng.fill_bytes(&mut buf);
                        d.add(&buf);
                    }
                    3 => {
                        // Word positions anywhere, near zero, and near the end of the stream (2^68).
                        let pos = match g.next() % 4 {
                            0 => u128::from(g.next()),
                            1 => (1u128 << 68) - u128::from(g.next() % 200),
                            2 => (u128::from(g.next()) << 64) | u128::from(g.next()),
                            _ => u128::from(g.next() % 1000),
                        };
                        rng.set_word_pos(pos);
                    }
                    4 => rng.set_stream(if g.next() % 2 == 0 { g.next() } else { g.next() % 4 }),
                    5 => d.add(&rng.get_word_pos().to_le_bytes()),
                    6 => {
                        d.add(&rng.get_stream().to_le_bytes());
                        d.add(&rng.get_seed());
                    }
                    7 => {
                        // `==` with a clone, and with a generator seeked to the same position.
                        let clone = rng.clone();
                        let mut other = <$Rng>::from_seed(rng.get_seed());
                        other.set_stream(rng.get_stream());
                        other.set_word_pos(rng.get_word_pos());
                        d.add(&[u8::from(rng == clone), u8::from(rng == other)]);
                    }
                    8 => {
                        let json = serde_json::to_string(&rng).unwrap();
                        let back: $Rng = serde_json::from_str(&json).unwrap();
                        d.add(json.as_bytes());
                        d.add(serde_json::to_string(&back).unwrap().as_bytes());
                    }
                    _ => d.add(format!("{:?}", rng).as_bytes()),
                }
            }
            println!("{} case {}: {:016x}", $name, case, d.0);
        }
    }};
}

fn main() {
    let mut total = 0u64;
    run!(ChaCha20Rng, "ChaCha20", 2000, 200, total);
    run!(ChaCha12Rng, "ChaCha12", 1000, 200, total);
    run!(ChaCha8Rng, "ChaCha8", 1000, 200, total);
    println!("calls: {}", total);

    // Issue 1 in ISSUES.md: `get_word_pos` near the end of the stream.
    let mut a = ChaCha20Rng::from_seed([1; 32]);
    a.set_word_pos((1 << 68) - 11);
    for _ in 0..15 {
        a.next_u32(); // now at position 4 (modulo 2^68)
    }
    let mut b = ChaCha20Rng::from_seed([1; 32]);
    b.set_word_pos(4);
    println!("issue 1: a.get_word_pos() = {}", a.get_word_pos());
    println!("issue 1: b.get_word_pos() = {}", b.get_word_pos());
    println!("issue 1: same next output: {}", a.clone().next_u64() == b.clone().next_u64());
    println!("issue 1: a == b: {}", a == b);
    println!("issue 1: serialized: {}", serde_json::to_string(&a).unwrap());
    // The serde round trip does not give back an equal generator.
    let back: ChaCha20Rng = serde_json::from_str(&serde_json::to_string(&a).unwrap()).unwrap();
    println!("issue 1: a == deserialize(serialize(a)): {}", a == back);
    println!("issue 1: deserialize(serialize(a)).get_word_pos() = {}", back.get_word_pos());

    // Issue 6 in ISSUES.md: every core formats as `ChaChaXCore {}`.
    println!("issue 6: {:?}", ChaCha8Rng::from_seed([0; 32]));
    println!("issue 6: {:?}", ChaCha20Rng::from_seed([0; 32]));
}
