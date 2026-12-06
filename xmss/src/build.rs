//! Signatures without a secret key, and the search for a digest.
//!
//! A verifier sees a root and a public parameter of a key, and nothing of its tree. So a
//! signature verifies under the key whose root is the one that it reaches, whatever its chain
//! values and its siblings are. There are two ways to build one:
//!
//!  - From chain values. The digest gives the digits, each value is taken for the one of its
//!    chain at its digit, and the root follows. Any bytes do for the values and the siblings.
//!  - From chain starts, as a signer does. The ends of the chains, the leaf and the root are
//!    known before any digest, so the message can have the key in it, as the one of a proof of
//!    possession has. `OneTimeKey` is this way.
//!
//! Both need a digest with the digits that a case asks for, most often a codeword. `search`
//! finds one over the randomizer, or over the message when the case fixes the randomizer.

use std::array;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use crate::bytes::labeled;
use crate::explain;
use crate::leanvm::{
    self, CHAINS, Digest, HEIGHT, Key, LAST_POSITION, LeafIndex, Message, N, PublicParam,
    Randomizer, Searched, Signature, TARGET_SUM, Trials,
};
use crate::threads;

/// 16 bytes drawn from a label.
pub fn drawn(label: &str) -> Digest {
    labeled(label)[..N].try_into().unwrap()
}

/// 64 chain values drawn from a label.
pub fn drawn_values(label: &str) -> [Digest; CHAINS] {
    array::from_fn(|chain| drawn(&format!("{label} chain {chain}")))
}

/// 32 siblings drawn from a label.
pub fn drawn_path(label: &str) -> [Digest; HEIGHT] {
    array::from_fn(|level| drawn(&format!("{label} sibling {level}")))
}

/// The key that a signature reaches: the root at the end of its path, with `param`. If the
/// digest of the signature is a codeword, the signature verifies under this key.
pub fn key_reached(param: &PublicParam, message: &Message, signature: &Signature) -> Key {
    leanvm::key_of(&explain::walk(param, message, signature).reached(), param)
}

/// The chains of a one-time key, from starts that aren't a secret.
#[derive(Clone, Debug)]
pub struct OneTimeKey {
    pub param: PublicParam,
    pub leaf: LeafIndex,
    /// The value of each chain at position 0.
    pub starts: [Digest; CHAINS],
}

impl OneTimeKey {
    /// The one-time key at `leaf` under `param` whose starts are drawn from `label`.
    pub fn drawn(label: &str, param: &PublicParam, leaf: LeafIndex) -> Self {
        Self {
            param: *param,
            leaf,
            starts: array::from_fn(|chain| drawn(&format!("{label} chain start {chain}"))),
        }
    }

    /// The value of a chain at a position.
    pub fn value(&self, chain: usize, position: usize) -> Digest {
        leanvm::chain(
            &self.param,
            self.leaf,
            chain,
            0,
            position,
            self.starts[chain],
        )
    }

    /// The leaf of the tree for this one-time key, which hashes the ends of its chains.
    pub fn leaf_hash(&self) -> Digest {
        let ends = array::from_fn(|chain| self.value(chain, LAST_POSITION));
        leanvm::leaf_hash(&self.param, self.leaf, &ends)
    }

    /// The key under which this one-time key is at its leaf, with `path` as the siblings above
    /// it. It doesn't depend on any message.
    pub fn key(&self, path: &[Digest; HEIGHT]) -> Key {
        let mut node = self.leaf_hash();
        for (level, sibling) in path.iter().enumerate() {
            let children = match (self.leaf >> level) & 1 {
                0 => [node, *sibling],
                _ => [*sibling, node],
            };
            let index = (u64::from(self.leaf) >> (level + 1)) as u32;
            node = leanvm::node(&self.param, level + 1, index, &children);
        }
        leanvm::key_of(&node, &self.param)
    }

    /// The signature of `message` with `randomizer`: each chain at the digit of the digest,
    /// whatever the digits sum to. It reaches the root of `key(path)`, so it verifies under
    /// that key when the digest is a codeword, and it fails the codeword check alone when it
    /// isn't. Like a secret key, a one-time key signs one digest.
    pub fn sign(
        &self,
        message: &Message,
        randomizer: &Randomizer,
        path: &[Digest; HEIGHT],
    ) -> Signature {
        let digest = leanvm::message_digest(&self.param, self.leaf, randomizer, message);
        leanvm::opened(&self.key(path), self.leaf, &digest);
        let digits = leanvm::digits(&digest);
        Signature {
            leaf: self.leaf,
            randomizer: *randomizer,
            values: array::from_fn(|chain| self.value(chain, usize::from(digits[chain]))),
            path: *path,
        }
    }
}

/// What a search looks for in a digest: the sum of its 64 digits, the bits that it has under a
/// mask, and a byte that it has somewhere. The digest is the little-endian number of its 16
/// bytes, and digit `i` is its bits `2i` and `2i + 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pattern {
    sum: usize,
    mask: u128,
    bits: u128,
    byte: Option<u8>,
}

impl Pattern {
    /// A codeword.
    pub const CODEWORD: Self = Self::sum(TARGET_SUM);

    /// A digest whose digits sum to `sum`.
    pub const fn sum(sum: usize) -> Self {
        assert!(sum <= LAST_POSITION * CHAINS, "no digest has that sum");
        Self {
            sum,
            mask: 0,
            bits: 0,
            byte: None,
        }
    }

    /// The same, for a digest that also has `bits` under `mask`.
    pub const fn with_bits(self, mask: u128, bits: u128) -> Self {
        assert!(bits & !mask == 0, "bits outside the mask");
        Self { mask, bits, ..self }
    }

    /// The same, for a digest that also has `byte` as one of its 16 bytes.
    pub const fn with_byte(self, byte: u8) -> Self {
        Self {
            byte: Some(byte),
            ..self
        }
    }

    pub fn fits(&self, digest: u128) -> bool {
        digest & self.mask == self.bits
            && digit_sum(digest) == self.sum
            && self
                .byte
                .is_none_or(|byte| digest.to_le_bytes().contains(&byte))
    }
}

/// The sum of the 64 digits of a digest. A digit is its low bit plus twice its high bit, so the
/// sum is the ones at the even bits plus twice the ones at the odd bits.
pub fn digit_sum(digest: u128) -> usize {
    const LOW: u128 = u128::MAX / 3;
    ((digest & LOW).count_ones() + 2 * (digest & !LOW).count_ones()) as usize
}

/// The first randomizer from `first` on with which the digest of `message` fits `pattern`, at
/// `leaf` under `param`. The randomizers are tried as leanVM's signer tries them: the
/// little-endian number of `first`, plus a counter.
pub fn search_randomizer(
    param: &PublicParam,
    leaf: LeafIndex,
    message: &Message,
    first: &Randomizer,
    pattern: Pattern,
) -> Randomizer {
    let trials = Trials::new(param, leaf, message, first, Searched::Randomizer);
    let first = u128::from_le_bytes(*first);
    let counter = least(&trials, first, pattern, threads::cores());
    first.wrapping_add(u128::from(counter)).to_le_bytes()
}

/// The first message from `first` on whose digest with `randomizer` fits `pattern`. For a case
/// that fixes its randomizer. The second half of the message is searched, as a randomizer is,
/// and the first half stays.
pub fn search_message(
    param: &PublicParam,
    leaf: LeafIndex,
    first: &Message,
    randomizer: &Randomizer,
    pattern: Pattern,
) -> Message {
    let trials = Trials::new(param, leaf, first, randomizer, Searched::MessageEnd);
    let end = u128::from_le_bytes(first[N..].try_into().unwrap());
    let counter = least(&trials, end, pattern, threads::cores());
    let mut message = *first;
    message[N..].copy_from_slice(&end.wrapping_add(u128::from(counter)).to_le_bytes());
    message
}

/// Trials hashed at once, as leanVM's signer does.
const BATCH: usize = 64;
/// Counters that a thread takes at once.
const CHUNK: u64 = 16 * BATCH as u64;
/// Where a search gives up. A codeword takes about 2^17 trials, and the rarest digest that the
/// vectors ask for about 2^26.
const LIMIT: u64 = 1 << 36;

/// The least counter `c` for which the digest of the trial `first + c` fits `pattern`.
///
/// The threads take chunks of counters in order, and none stops before every chunk below the
/// best hit so far was searched. So the answer is the least counter whatever the number of
/// threads, and the bytes of a case don't depend on the machine that writes it.
fn least(trials: &Trials, first: u128, pattern: Pattern, threads: usize) -> u64 {
    let next = AtomicU64::new(0);
    let best = AtomicU64::new(u64::MAX);
    thread::scope(|s| {
        for _ in 0..threads.max(1) {
            s.spawn(|| {
                loop {
                    let from = next.fetch_add(CHUNK, Ordering::Relaxed);
                    // `best` only goes down, and the chunks after this one start higher.
                    if from >= best.load(Ordering::Relaxed) || from >= LIMIT {
                        break;
                    }
                    if let Some(hit) = least_in_chunk(trials, first, pattern, from) {
                        best.fetch_min(hit, Ordering::Relaxed);
                    }
                }
            });
        }
    });
    let best = best.into_inner();
    assert!(best != u64::MAX, "no digest fits in {LIMIT} trials");
    best
}

/// The least counter of the chunk that starts at `from` whose digest fits, if any does.
fn least_in_chunk(trials: &Trials, first: u128, pattern: Pattern, from: u64) -> Option<u64> {
    let (mut values, mut digests) = ([0; BATCH], [0; BATCH]);
    (from..from + CHUNK).step_by(BATCH).find_map(|start| {
        for (counter, value) in (start..).zip(&mut values) {
            *value = first.wrapping_add(u128::from(counter));
        }
        trials.digests(&values, &mut digests);
        let hit = digests.iter().position(|&digest| pattern.fits(digest))?;
        Some(start + hit as u64)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::explain::{Check, agrees};
    use crate::leanvm::Answer;

    const LEAVES: [LeafIndex; 4] = [0, 0xffff_ffff, 0xa5c3_7e19, 0x0000_0100];

    fn number(bytes: &Digest) -> u128 {
        u128::from_le_bytes(*bytes)
    }

    /// The first counter that fits, one trial at a time with `message_digest`.
    fn least_one_by_one(
        param: &PublicParam,
        leaf: LeafIndex,
        message: &Message,
        first: &Randomizer,
        pattern: Pattern,
    ) -> u64 {
        (0u64..)
            .find(|&counter| {
                let randomizer = number(first).wrapping_add(counter.into()).to_le_bytes();
                pattern.fits(number(&leanvm::message_digest(
                    param,
                    leaf,
                    &randomizer,
                    message,
                )))
            })
            .unwrap()
    }

    #[test]
    fn digit_sum_is_the_sum_of_the_digits() {
        assert_eq!(digit_sum(0), 0);
        assert_eq!(digit_sum(u128::MAX), 192);
        for i in 0..200 {
            let digest = drawn(&format!("digit sum {i}"));
            let digits = leanvm::digits(&digest);
            let sum: usize = digits.iter().map(|&digit| usize::from(digit)).sum();
            assert_eq!(digit_sum(number(&digest)), sum);
        }
        // Each digit alone, at each of its values.
        for i in 0..CHAINS {
            for digit in 0..4u128 {
                assert_eq!(digit_sum(digit << (2 * i)), digit as usize);
            }
        }
    }

    /// A search gives the least counter, on one thread and on many. The patterns here fit
    /// often, so several chunks have a hit and a later chunk can finish first. The answer is
    /// also the one of a scan that hashes one trial at a time with leanVM's `message_digest`.
    #[test]
    fn a_search_gives_the_least_counter_on_any_number_of_threads() {
        let param = drawn("search parameter");
        for (i, pattern) in [
            Pattern::sum(96),
            Pattern::sum(100),
            Pattern::sum(120),
            Pattern::sum(96).with_bits(0xff, 0x5a),
            Pattern::CODEWORD,
        ]
        .into_iter()
        .enumerate()
        {
            for leaf in LEAVES {
                let message = labeled(&format!("search message {i} {leaf}"));
                let first = drawn(&format!("search randomizer {i} {leaf}"));
                let trials = Trials::new(&param, leaf, &message, &first, Searched::Randomizer);
                let one = least(&trials, number(&first), pattern, 1);
                for threads in [2, 3, 16, 64] {
                    assert_eq!(least(&trials, number(&first), pattern, threads), one);
                }
                assert_eq!(
                    one,
                    least_one_by_one(&param, leaf, &message, &first, pattern)
                );
            }
        }
    }

    /// A randomizer near the end of its range wraps around, as leanVM's signer does.
    #[test]
    fn a_search_wraps_the_randomizer() {
        let param = drawn("wrap parameter");
        let first = (u128::MAX - 3).to_le_bytes();
        let pattern = Pattern::sum(96);
        // The first message whose search has to go past the end.
        let (message, counter) = (0..)
            .map(|i| labeled(&format!("wrap message {i}")))
            .map(|message| {
                (
                    message,
                    least_one_by_one(&param, 7, &message, &first, pattern),
                )
            })
            .find(|(_, counter)| *counter > 3)
            .unwrap();
        let found = search_randomizer(&param, 7, &message, &first, pattern);
        assert_eq!(number(&found), u128::from(counter) - 4);
        assert!(pattern.fits(number(&leanvm::message_digest(&param, 7, &found, &message))));
    }

    /// A signature from chain values that are any bytes verifies under the key that it reaches,
    /// at each kind of leaf. So does one with zeros and with `0xff` in its values and siblings.
    #[test]
    fn from_chain_values() {
        for leaf in LEAVES {
            for (name, fill) in [("drawn", None), ("zeros", Some(0x00)), ("ones", Some(0xff))] {
                let label = format!("from values {name} {leaf}");
                let param = drawn(&format!("{label} parameter"));
                let message = labeled(&format!("{label} message"));
                let randomizer = search_randomizer(
                    &param,
                    leaf,
                    &message,
                    &drawn(&format!("{label} randomizer")),
                    Pattern::CODEWORD,
                );
                let signature = Signature {
                    leaf,
                    randomizer,
                    values: fill.map_or(drawn_values(&label), |byte| [[byte; N]; CHAINS]),
                    path: fill.map_or(drawn_path(&label), |byte| [[byte; N]; HEIGHT]),
                };
                let key = key_reached(&param, &message, &signature);
                let explained = agrees(&key, &message, &signature.to_bytes());
                assert_eq!(explained.fails, [], "{label}");
                assert_eq!(explained.answer(), Answer::True);
            }
        }
    }

    /// A signature from chain starts verifies under a key that is known before the message.
    /// Here the message hashes the key, as the one of a proof of possession does.
    #[test]
    fn from_chain_starts() {
        for leaf in LEAVES {
            let label = format!("from starts {leaf}");
            let param = drawn(&format!("{label} parameter"));
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = drawn_path(&label);
            let key = one_time.key(&path);
            let message = leanvm::hash(&key);
            let first = drawn(&format!("{label} randomizer"));
            let randomizer = search_randomizer(&param, leaf, &message, &first, Pattern::CODEWORD);
            let signature = one_time.sign(&message, &randomizer, &path);
            assert_eq!(key_reached(&param, &message, &signature), key);
            assert_eq!(
                agrees(&key, &message, &signature.to_bytes()).fails,
                [],
                "{label}"
            );
        }
    }

    /// With a digest whose digits sum to one less or one more than the target, a signature from
    /// chain starts reaches the root of its key, and the codeword check alone rejects it. The
    /// same holds from chain values, under the key that the signature reaches.
    #[test]
    fn a_digit_sum_off_by_one_fails_the_codeword_alone() {
        for sum in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let label = format!("sum {sum}");
            let (param, leaf) = (drawn(&format!("{label} parameter")), 0x8000_0001);
            let message = labeled(&format!("{label} message"));
            let first = drawn(&format!("{label} randomizer"));
            let randomizer = search_randomizer(&param, leaf, &message, &first, Pattern::sum(sum));

            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = drawn_path(&label);
            let signature = one_time.sign(&message, &randomizer, &path);
            let explained = agrees(&one_time.key(&path), &message, &signature.to_bytes());
            assert_eq!(explained.fails, [Check::Codeword], "{label}");
            assert_eq!(explained.trace.unwrap().sum, sum);

            let signature = Signature {
                leaf,
                randomizer,
                values: drawn_values(&label),
                path,
            };
            let key = key_reached(&param, &message, &signature);
            let explained = agrees(&key, &message, &signature.to_bytes());
            assert_eq!(explained.fails, [Check::Codeword], "{label}");
        }
    }

    /// A search over the message keeps the randomizer that a case fixes, of zeros and of `0xff`,
    /// and the first half of the message.
    #[test]
    fn a_search_over_the_message() {
        for (name, randomizer) in [("zeros", [0x00; N]), ("ones", [0xff; N])] {
            let label = format!("message search {name}");
            let (param, leaf) = (drawn(&format!("{label} parameter")), 0x0102_0304);
            let first = labeled(&format!("{label} message"));
            let message = search_message(&param, leaf, &first, &randomizer, Pattern::CODEWORD);
            assert_eq!(message[..N], first[..N]);
            assert_ne!(message[N..], first[N..]);
            let signature = Signature {
                leaf,
                randomizer,
                values: drawn_values(&label),
                path: drawn_path(&label),
            };
            let key = key_reached(&param, &message, &signature);
            assert_eq!(
                agrees(&key, &message, &signature.to_bytes()).fails,
                [],
                "{label}"
            );
        }
    }

    /// A pattern with bits: the digest of the old scheme's codeword, whose last 6 digits are
    /// zero and whose other digits sum to 106.
    #[test]
    fn a_search_for_bits() {
        let old = Pattern::sum(106).with_bits(!0 << (2 * 58), 0);
        let (param, leaf) = (drawn("bits parameter"), 0);
        let message = labeled("bits message");
        let randomizer = search_randomizer(&param, leaf, &message, &drawn("bits"), old);
        let digits = leanvm::digits(&leanvm::message_digest(&param, leaf, &randomizer, &message));
        assert!(digits[58..].iter().all(|&digit| digit == 0));
        assert_eq!(
            digits
                .iter()
                .map(|&digit| usize::from(digit))
                .sum::<usize>(),
            106
        );
    }

    /// The value of a chain at a position is one step from the value before it, and a signature
    /// has each chain at its digit.
    #[test]
    fn a_one_time_key_opens_each_chain_at_its_digit() {
        let (param, leaf) = (drawn("open parameter"), 0x5555_5555);
        let one_time = OneTimeKey::drawn("open", &param, leaf);
        for chain in [0, 1, 31, 63] {
            assert_eq!(one_time.value(chain, 0), one_time.starts[chain]);
            for position in 0..LAST_POSITION {
                let next = leanvm::chain(
                    &param,
                    leaf,
                    chain,
                    position,
                    position + 1,
                    one_time.value(chain, position),
                );
                assert_eq!(one_time.value(chain, position + 1), next);
            }
        }
        let message = labeled("open message");
        let randomizer =
            search_randomizer(&param, leaf, &message, &drawn("open"), Pattern::CODEWORD);
        let signature = one_time.sign(&message, &randomizer, &drawn_path("open"));
        let digits = leanvm::digits(&leanvm::message_digest(&param, leaf, &randomizer, &message));
        for chain in 0..CHAINS {
            assert_eq!(
                signature.values[chain],
                one_time.value(chain, usize::from(digits[chain]))
            );
        }
    }
}
