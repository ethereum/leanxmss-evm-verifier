//! Signatures without a secret key, and the search for a digest.
//!
//! Because the message digest `D = Keccak(R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e))` binds the
//! public key's `root`, a signature without a secret key is built from chain starts
//! (`OneTimeKey`): the chain ends, leaf and path fold give `reached_root` before any digest is
//! chosen, then `pk.root` is fixed (to `reached_root` for a valid or codeword-only case, or to
//! another root for a root-only rejection), then `search_randomizer` or `search_message` finds
//! a digest with that `pk.root` fixed, and finally each chain is opened to its digit.

use std::array;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use crate::bytes::labeled;
use crate::leanvm::{
    self, CHAINS, Digest, HEIGHT, Key, LAST_POSITION, LeafIndex, Message, N, PublicParam,
    Randomizer, Searched, Signature, TARGET_SUM, Trials,
};
use crate::threads;

/// 18 bytes drawn from a label.
pub fn drawn(label: &str) -> Digest {
    labeled(label)[..N].try_into().unwrap()
}

/// 32 siblings drawn from a label.
pub fn drawn_path(label: &str) -> [Digest; HEIGHT] {
    array::from_fn(|level| drawn(&format!("{label} sibling {level}")))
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

    /// The leaf hash and all 32 Merkle nodes from level 1 to 32 reached by folding `path`.
    /// Depends only on `starts`, `param`, `leaf` and `path`, not on any digest.
    pub fn path_trace(&self, path: &[Digest; HEIGHT]) -> (Digest, [Digest; HEIGHT]) {
        let leaf = self.leaf_hash();
        let mut nodes = [[0; N]; HEIGHT];
        let mut node = leaf;
        for (level, sibling) in path.iter().enumerate() {
            let children = match (self.leaf >> level) & 1 {
                0 => [node, *sibling],
                _ => [*sibling, node],
            };
            let index = (u64::from(self.leaf) >> (level + 1)) as u32;
            node = leanvm::node(&self.param, level + 1, index, &children);
            nodes[level] = node;
        }
        (leaf, nodes)
    }

    /// The root reached by folding `path`, without wrapping in a public key.
    pub fn root(&self, path: &[Digest; HEIGHT]) -> Digest {
        self.path_trace(path).1[HEIGHT - 1]
    }

    /// The root reached by folding `path` when the two children at `swapped_level` (1..=32) are
    /// hashed in the opposite order.
    pub fn root_with_swap(&self, path: &[Digest; HEIGHT], swapped_level: usize) -> Digest {
        let (leaf, nodes) = self.path_trace(path);
        let mut node = match swapped_level {
            1 => leaf,
            level => nodes[level - 2],
        };
        for at in swapped_level..=HEIGHT {
            let sibling = path[at - 1];
            let right = (self.leaf >> (at - 1)) & 1 == 1;
            let children = match right != (at == swapped_level) {
                true => [sibling, node],
                false => [node, sibling],
            };
            let index = (u64::from(self.leaf) >> at) as u32;
            node = leanvm::node(&self.param, at, index, &children);
        }
        node
    }

    /// The key under which this one-time key is at its leaf, with `path` as the siblings above
    /// it. It doesn't depend on any message.
    pub fn key(&self, path: &[Digest; HEIGHT]) -> Key {
        leanvm::key_of(&self.root(path), &self.param)
    }

    /// Opens each chain to its digit of the digest computed under `pk_root`. When `pk_root` is
    /// `self.root(path)`, the signature reaches `pk_root` (verifying if the digest is a codeword,
    /// or failing codeword alone if not). When `pk_root` is another root and the digest is a
    /// codeword, the signature fails the root comparison alone.
    pub fn sign_for(
        &self,
        pk_root: &Digest,
        message: &Message,
        randomizer: &Randomizer,
        path: &[Digest; HEIGHT],
    ) -> Signature {
        let digest = leanvm::message_digest(randomizer, &self.param, pk_root, self.leaf, message);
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

/// What a search looks for in an 18-byte digest: the sum of its 72 digits, the bits that it has
/// under a mask, and a byte that it has somewhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pattern {
    sum: usize,
    mask: Digest,
    bits: Digest,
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
            mask: [0; N],
            bits: [0; N],
            byte: None,
        }
    }

    /// The same, requiring chain `chain` (0..72) to have MSB-first base-4 digit `digit` (0..4).
    pub const fn with_digit(mut self, chain: usize, digit: u8) -> Self {
        assert!(chain < CHAINS && digit < 4, "bad chain or digit");
        let shift = 6 - 2 * (chain % 4);
        let byte = chain / 4;
        self.mask[byte] |= 3 << shift;
        self.bits[byte] = (self.bits[byte] & !(3 << shift)) | (digit << shift);
        self
    }

    /// The same, for a digest that also has `byte` as one of its 18 bytes.
    pub const fn with_byte(self, byte: u8) -> Self {
        Self {
            byte: Some(byte),
            ..self
        }
    }

    #[inline]
    pub fn fits(&self, digest: &Digest) -> bool {
        if digit_sum(digest) != self.sum {
            return false;
        }
        for i in 0..N {
            if digest[i] & self.mask[i] != self.bits[i] {
                return false;
            }
        }
        self.byte.is_none_or(|byte| digest.contains(&byte))
    }
}

/// The sum of the 72 digits of an 18-byte digest. Each 2-bit digit contributes its low bit plus
/// twice its high bit, regardless of digit order within each byte.
#[inline]
pub fn digit_sum(digest: &Digest) -> usize {
    const LOW128: u128 = u128::MAX / 3;
    const LOW16: u16 = u16::MAX / 3;
    let first = u128::from_le_bytes(digest[..16].try_into().unwrap());
    let tail = u16::from_le_bytes(digest[16..].try_into().unwrap());
    ((first & LOW128).count_ones()
        + 2 * (first & !LOW128).count_ones()
        + (tail & LOW16).count_ones()
        + 2 * (tail & !LOW16).count_ones()) as usize
}

/// The first randomizer from `first` on with which the digest of `message` fits `pattern`, at
/// `leaf` under `(root, param)`. Trials advance by 144-bit big-endian addition, matching
/// leanVM's signer.
pub fn search_randomizer(
    param: &PublicParam,
    root: &Digest,
    leaf: LeafIndex,
    message: &Message,
    first: &Randomizer,
    pattern: Pattern,
) -> Randomizer {
    let trials = Trials::new(param, root, leaf, message, first, Searched::Randomizer);
    let counter = least(&trials, first, pattern, threads::cores());
    leanvm::be144_add(first, counter)
}

/// The first message from `first` on whose digest with `randomizer` fits `pattern`. For a case
/// that fixes its randomizer. The second 18-byte half of the 36-byte message is searched, and
/// the first 18 bytes stay fixed.
pub fn search_message(
    param: &PublicParam,
    root: &Digest,
    leaf: LeafIndex,
    first: &Message,
    randomizer: &Randomizer,
    pattern: Pattern,
) -> Message {
    let trials = Trials::new(param, root, leaf, first, randomizer, Searched::MessageEnd);
    let end: Digest = first[N..].try_into().unwrap();
    let counter = least(&trials, &end, pattern, threads::cores());
    let mut message = *first;
    message[N..].copy_from_slice(&leanvm::be144_add(&end, counter));
    message
}

/// Trials hashed at once, as leanVM's signer does.
const BATCH: usize = 64;
/// Counters that a thread takes at once.
const CHUNK: u64 = 16 * BATCH as u64;
/// Where a search gives up. A codeword takes about 2^17 trials, and the rarest digest that the
/// vectors ask for about 2^26.
const LIMIT: u64 = 1 << 36;

/// The least counter `c` for which the digest of the trial `be144_add(first, c)` fits `pattern`.
///
/// The threads take chunks of counters in order, and none stops before every chunk below the
/// best hit so far was searched. So the answer is the least counter whatever the number of
/// threads, and the bytes of a case don't depend on the machine that writes it.
fn least(trials: &Trials, first: &Digest, pattern: Pattern, threads: usize) -> u64 {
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
fn least_in_chunk(trials: &Trials, first: &Digest, pattern: Pattern, from: u64) -> Option<u64> {
    let (mut values, mut digests) = ([[0; N]; BATCH], [[0; N]; BATCH]);
    (from..from + CHUNK).step_by(BATCH).find_map(|start| {
        for (counter, value) in (start..).zip(&mut values) {
            *value = leanvm::be144_add(first, counter);
        }
        trials.digests(&values, &mut digests);
        let hit = digests.iter().position(|digest| pattern.fits(digest))?;
        Some(start + hit as u64)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::labeled_message;
    use crate::explain::{Check, agrees};

    const LEAVES: [LeafIndex; 4] = [0, 0xffff_ffff, 0xa5c3_7e19, 0x0000_0100];

    /// The first counter that fits, one trial at a time with `message_digest`.
    fn least_one_by_one(
        param: &PublicParam,
        root: &Digest,
        leaf: LeafIndex,
        message: &Message,
        first: &Randomizer,
        pattern: Pattern,
    ) -> u64 {
        (0u64..)
            .find(|&counter| {
                let randomizer = leanvm::be144_add(first, counter);
                pattern.fits(&leanvm::message_digest(
                    &randomizer,
                    param,
                    root,
                    leaf,
                    message,
                ))
            })
            .unwrap()
    }

    #[test]
    fn digit_sum_is_the_sum_of_the_digits() {
        assert_eq!(digit_sum(&[0; N]), 0);
        assert_eq!(digit_sum(&[0xff; N]), 216);
        for i in 0..200 {
            let digest = drawn(&format!("digit sum {i}"));
            let digits = leanvm::digits(&digest);
            let sum: usize = digits.iter().map(|&digit| usize::from(digit)).sum();
            assert_eq!(digit_sum(&digest), sum);
        }
        // Each MSB-first digit alone, at each of its values.
        for i in 0..CHAINS {
            for digit in 0..4u8 {
                let mut digest = [0u8; N];
                digest[i / 4] = digit << (6 - 2 * (i % 4));
                assert_eq!(digit_sum(&digest), usize::from(digit));
                let decoded = leanvm::digits(&digest);
                assert_eq!(decoded[i], digit);
                assert!(decoded.iter().enumerate().all(|(j, &d)| j == i || d == 0));
            }
        }
    }

    #[test]
    fn be144_add_carries_and_wraps() {
        let mut base = [0xff; N];
        assert_eq!(leanvm::be144_add(&base, 1), [0; N]);
        let mut expected = [0; N];
        expected[N - 1] = 1;
        assert_eq!(leanvm::be144_add(&base, 2), expected);

        base[..2].copy_from_slice(&[0x00, 0x07]);
        let mut carried = [0; N];
        carried[1] = 0x08;
        assert_eq!(leanvm::be144_add(&base, 1), carried);
    }

    /// A search gives the least counter, on one thread and on many. The patterns here fit
    /// often, so several chunks have a hit and a later chunk can finish first. The answer is
    /// also the one of a scan that hashes one trial at a time with leanVM's `message_digest`.
    #[test]
    fn a_search_gives_the_least_counter_on_any_number_of_threads() {
        let param = drawn("search parameter");
        let root = drawn("search root");
        // Byte 0 == 0x5a == 01_01_10_10_2 -> MSB-first digits (1, 1, 2, 2).
        let byte_0_5a = Pattern::sum(108)
            .with_digit(0, 1)
            .with_digit(1, 1)
            .with_digit(2, 2)
            .with_digit(3, 2);
        for (i, pattern) in [
            Pattern::sum(108),
            Pattern::sum(115),
            Pattern::sum(130),
            byte_0_5a,
            Pattern::CODEWORD,
        ]
        .into_iter()
        .enumerate()
        {
            for leaf in LEAVES {
                let message = labeled_message(&format!("search message {i} {leaf}"));
                let first = drawn(&format!("search randomizer {i} {leaf}"));
                let trials =
                    Trials::new(&param, &root, leaf, &message, &first, Searched::Randomizer);
                let one = least(&trials, &first, pattern, 1);
                for threads in [2, 3, 16, 64] {
                    assert_eq!(least(&trials, &first, pattern, threads), one);
                }
                assert_eq!(
                    one,
                    least_one_by_one(&param, &root, leaf, &message, &first, pattern)
                );
            }
        }
    }

    /// A randomizer near the end of its 144-bit range wraps around, as leanVM's signer does.
    #[test]
    fn a_search_wraps_the_randomizer() {
        let param = drawn("wrap parameter");
        let root = drawn("wrap root");
        let mut first = [0xff; N];
        first[N - 1] = 0xfc; // 2^144 - 4
        let pattern = Pattern::sum(108);
        // The first message whose search has to go past the end.
        let (message, counter) = (0..)
            .map(|i| labeled_message(&format!("wrap message {i}")))
            .map(|message| {
                (
                    message,
                    least_one_by_one(&param, &root, 7, &message, &first, pattern),
                )
            })
            .find(|(_, counter)| *counter > 3)
            .unwrap();
        let found = search_randomizer(&param, &root, 7, &message, &first, pattern);
        let mut expected = [0; N];
        expected[N - 8..].copy_from_slice(&(counter - 4).to_be_bytes());
        assert_eq!(found, expected);
        assert!(pattern.fits(&leanvm::message_digest(&found, &param, &root, 7, &message)));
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
            let root = one_time.root(&path);
            let key = leanvm::key_of(&root, &param);
            let mut message = [0; leanvm::MESSAGE_SIZE];
            message[..32].copy_from_slice(&leanvm::hash(&key));
            let first = drawn(&format!("{label} randomizer"));
            let randomizer =
                search_randomizer(&param, &root, leaf, &message, &first, Pattern::CODEWORD);
            let signature = one_time.sign_for(&root, &message, &randomizer, &path);
            assert_eq!(
                agrees(&key, &message, &signature.to_bytes()).fails,
                [],
                "{label}"
            );
        }
    }

    /// With a digest whose digits sum to one less or one more than the target, a signature from
    /// chain starts reaches the root of its key, and the codeword check alone rejects it.
    #[test]
    fn a_digit_sum_off_by_one_fails_the_codeword_alone() {
        for sum in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let label = format!("sum {sum}");
            let (param, leaf) = (drawn(&format!("{label} parameter")), 0x8000_0001);
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = drawn_path(&label);
            let root = one_time.root(&path);
            let key = leanvm::key_of(&root, &param);
            let message = labeled_message(&format!("{label} message"));
            let first = drawn(&format!("{label} randomizer"));
            let randomizer =
                search_randomizer(&param, &root, leaf, &message, &first, Pattern::sum(sum));
            let signature = one_time.sign_for(&root, &message, &randomizer, &path);
            let explained = agrees(&key, &message, &signature.to_bytes());
            assert_eq!(explained.fails, [Check::Codeword], "{label}");
            assert_eq!(explained.trace.unwrap().sum, sum);
        }
    }

    /// A search over the message keeps the randomizer that a case fixes, of zeros and of `0xff`,
    /// and the first 18 bytes of the message.
    #[test]
    fn a_search_over_the_message() {
        for (name, randomizer) in [("zeros", [0x00; N]), ("ones", [0xff; N])] {
            let label = format!("message search {name}");
            let (param, leaf) = (drawn(&format!("{label} parameter")), 0x0102_0304);
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = drawn_path(&label);
            let root = one_time.root(&path);
            let key = leanvm::key_of(&root, &param);
            let first = labeled_message(&format!("{label} message"));
            let message =
                search_message(&param, &root, leaf, &first, &randomizer, Pattern::CODEWORD);
            assert_eq!(message[..N], first[..N]);
            assert_ne!(message[N..], first[N..]);
            let signature = one_time.sign_for(&root, &message, &randomizer, &path);
            assert_eq!(
                agrees(&key, &message, &signature.to_bytes()).fails,
                [],
                "{label}"
            );
        }
    }

    /// A pattern with MSB-first digits: pinning specific chains to specific digits.
    #[test]
    fn a_search_for_bits() {
        let pattern = Pattern::CODEWORD
            .with_digit(0, 0)
            .with_digit(1, 3)
            .with_digit(70, 2)
            .with_digit(71, 1);
        let (param, root, leaf) = (drawn("bits parameter"), drawn("bits root"), 0);
        let message = labeled_message("bits message");
        let randomizer = search_randomizer(&param, &root, leaf, &message, &drawn("bits"), pattern);
        let digits = leanvm::digits(&leanvm::message_digest(
            &randomizer,
            &param,
            &root,
            leaf,
            &message,
        ));
        assert_eq!((digits[0], digits[1], digits[70], digits[71]), (0, 3, 2, 1));
        assert_eq!(
            digits
                .iter()
                .map(|&digit| usize::from(digit))
                .sum::<usize>(),
            TARGET_SUM
        );
    }

    /// The value of a chain at a position is one step from the value before it, and a signature
    /// has each chain at its digit.
    #[test]
    fn a_one_time_key_opens_each_chain_at_its_digit() {
        let (param, leaf) = (drawn("open parameter"), 0x5555_5555);
        let one_time = OneTimeKey::drawn("open", &param, leaf);
        for chain in [0, 1, 35, 71] {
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
        let path = drawn_path("open");
        let root = one_time.root(&path);
        let message = labeled_message("open message");
        let randomizer = search_randomizer(
            &param,
            &root,
            leaf,
            &message,
            &drawn("open"),
            Pattern::CODEWORD,
        );
        let signature = one_time.sign_for(&root, &message, &randomizer, &path);
        let digits = leanvm::digits(&leanvm::message_digest(
            &randomizer,
            &param,
            &root,
            leaf,
            &message,
        ));
        for chain in 0..CHAINS {
            assert_eq!(
                signature.values[chain],
                one_time.value(chain, usize::from(digits[chain]))
            );
        }
    }
}
