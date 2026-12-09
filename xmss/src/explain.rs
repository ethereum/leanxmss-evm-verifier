//! Verification step by step, from leanVM's building blocks: the digest, its digits, the ends of
//! the chains, the leaf and the node of every level, with the result of each check.
//!
//! leanVM's `verify` answers yes or no. This says which check rejects an input, so the generator
//! can assert that a case fails the check it is made for, and `cases.json` has it for every
//! case. It goes on after a check fails: with a digest that isn't a codeword, it walks the
//! chains by the digits that the digest has. On every input its answer has to be the one of
//! leanVM's `verify`.

use std::array;

use crate::leanvm::{
    self, Answer, CHAINS, Digest, HEIGHT, KEY_SIZE, Key, LAST_POSITION, LeafIndex, MESSAGE_SIZE,
    Message, N, SIGNATURE_SIZE, Signature, TARGET_SUM,
};

/// A check of a verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Check {
    /// The key and the message are 36 bytes, and the signature 1894.
    Size,
    /// The digits of the digest sum to `T`.
    Codeword,
    /// The path reaches the root of the key.
    Root,
}

impl Check {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Size => "size",
            Self::Codeword => "codeword",
            Self::Root => "root",
        }
    }
}

/// What a verification computes on the way to the root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    pub digest: Digest,
    /// The 72 digits of the digest.
    pub digits: [u8; CHAINS],
    /// Their sum, which is `T` for a codeword.
    pub sum: usize,
    /// The end of each chain, from the value of the signature at the position of its digit.
    pub ends: [Digest; CHAINS],
    /// The leaf of the one-time key, which hashes the ends.
    pub leaf: Digest,
    /// The node of the path at each level from 1 to 32. The last one is the root.
    pub nodes: [Digest; HEIGHT],
}

impl Trace {
    /// The root that the signature reaches.
    pub fn reached(&self) -> Digest {
        self.nodes[HEIGHT - 1]
    }

    pub fn codeword(&self) -> bool {
        self.sum == TARGET_SUM
    }
}

/// The steps of a verification under `key`. Both the root and the public parameter of `key`
/// enter the message digest.
pub fn walk(key: &Key, message: &Message, signature: &Signature) -> Trace {
    let e = signature.leaf;
    let root = leanvm::root_of(key);
    let param = leanvm::param_of(key);
    let digest = leanvm::message_digest(&signature.randomizer, &param, &root, e, message);
    let digits = leanvm::digits(&digest);
    let ends = array::from_fn(|i| {
        let from = usize::from(digits[i]);
        leanvm::chain(&param, e, i, from, LAST_POSITION, signature.values[i])
    });
    let leaf = leanvm::leaf_hash(&param, e, &ends);

    let mut nodes = [[0; N]; HEIGHT];
    let mut node = leaf;
    for (level, sibling) in signature.path.iter().enumerate() {
        // Bit `level` of the index says whether the node is the right child of its parent.
        let children = match (e >> level) & 1 {
            0 => [node, *sibling],
            _ => [*sibling, node],
        };
        // The index of the parent, in 64 bits: the last shift is by 32.
        let index = (u64::from(e) >> (level + 1)) as u32;
        node = leanvm::node(&param, level + 1, index, &children);
        nodes[level] = node;
    }

    Trace {
        digest,
        digits,
        sum: digits.iter().map(|&digit| usize::from(digit)).sum(),
        ends,
        leaf,
        nodes,
    }
}

/// What a verification of an input finds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Explained {
    /// The leaf index, when the signature has the 4 bytes of one.
    pub leaf: Option<LeafIndex>,
    /// The steps, when every field has its size. The spec has no steps for another size.
    pub trace: Option<Trace>,
    /// The checks that fail, in the order of `Check`. A wrong size is alone, since nothing
    /// after it runs.
    pub fails: Vec<Check>,
}

impl Explained {
    pub fn answer(&self) -> Answer {
        match self.fails.as_slice() {
            [] => Answer::True,
            [Check::Size] => Answer::Null,
            _ => Answer::False,
        }
    }
}

pub fn explain(key: &[u8], message: &[u8], signature: &[u8]) -> Explained {
    let leaf = signature
        .first_chunk()
        .map(|index| LeafIndex::from_le_bytes(*index));
    let (Ok(key), Ok(message), Ok(signature)) = (
        <&Key>::try_from(key),
        <&Message>::try_from(message),
        <&[u8; SIGNATURE_SIZE]>::try_from(signature),
    ) else {
        return Explained {
            leaf,
            trace: None,
            fails: vec![Check::Size],
        };
    };

    let trace = walk(key, message, &Signature::from_bytes(signature));
    let mut fails = Vec::new();
    if !trace.codeword() {
        fails.push(Check::Codeword);
    }
    if trace.reached() != leanvm::root_of(key) {
        fails.push(Check::Root);
    }
    Explained {
        leaf,
        trace: Some(trace),
        fails,
    }
}

const _: () = assert!(KEY_SIZE == 36 && MESSAGE_SIZE == 36);

/// What `explain` finds in an input, after checking that its answer is the one of leanVM's
/// `verify`. Every test of the generator that has an input goes through this.
#[cfg(test)]
pub fn agrees(key: &[u8], message: &[u8], signature: &[u8]) -> Explained {
    let explained = explain(key, message, signature);
    assert_eq!(
        explained.answer(),
        leanvm::verify(key, message, signature),
        "explain and leanVM's verify"
    );
    explained
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::{self, OneTimeKey, Pattern};
    use crate::bytes::{labeled, labeled_message};
    use crate::leanvm::{PATH_AT, RANDOMIZER_AT, SecretKey, VALUES_AT};

    /// A signature at each of four leaves: where every node is a left child, where every node
    /// is a right child, with both in each byte of the index, and with a high half of zeros.
    fn signed() -> Vec<(Key, Message, [u8; SIGNATURE_SIZE])> {
        [0, 0xffff_ffff, 0xa5c3_7e19, 0x0000_0100]
            .into_iter()
            .map(|leaf| {
                let secret = SecretKey::over(&labeled(&format!("explain {leaf}")), leaf..=leaf);
                let message = labeled_message(&format!("explain message {leaf}"));
                let signature = secret.sign(&message, leaf).to_bytes();
                (secret.public_key(), message, signature)
            })
            .collect()
    }

    /// A signature that leanVM signed passes every check, and its trace ends at the root of
    /// its key.
    #[test]
    fn signed_signatures_pass_every_check() {
        for (key, message, signature) in signed() {
            let explained = agrees(&key, &message, &signature);
            assert_eq!(explained.fails, []);
            assert_eq!(explained.answer(), Answer::True);
            let trace = explained.trace.unwrap();
            assert_eq!(trace.sum, TARGET_SUM);
            assert_eq!(trace.reached(), leanvm::root_of(&key));
            assert_eq!(
                explained.leaf,
                Some(u32::from_le_bytes(signature[..4].try_into().unwrap()))
            );
        }
    }

    /// One changed bit in each part of the input, and what it fails. A change to what the digest
    /// hashes (leaf index, randomizer, message, root, parameter) fails the codeword, and then
    /// the root too, since the chains are walked by other digits. A change to a chain value or
    /// a sibling leaves the digest as it was.
    #[test]
    fn a_changed_bit_fails_the_check_of_its_part() {
        let both = vec![Check::Codeword, Check::Root];
        let root = vec![Check::Root];
        for (key, message, signature) in signed() {
            let digest_parts = [0, 3, RANDOMIZER_AT, VALUES_AT - 1];
            for at in digest_parts {
                let mut changed = signature;
                changed[at] ^= 0x80;
                assert_eq!(agrees(&key, &message, &changed).fails, both, "byte {at}");
            }
            let other_parts = [VALUES_AT, PATH_AT - 1, PATH_AT, SIGNATURE_SIZE - 1];
            for at in other_parts {
                let mut changed = signature;
                changed[at] ^= 0x01;
                assert_eq!(agrees(&key, &message, &changed).fails, root, "byte {at}");
            }
            for at in [0, MESSAGE_SIZE - 1] {
                let mut changed = message;
                changed[at] ^= 0x01;
                assert_eq!(
                    agrees(&key, &changed, &signature).fails,
                    both,
                    "message {at}"
                );
            }
            // Both halves of the key (root and parameter) enter the message digest.
            for at in [0, N - 1, N, KEY_SIZE - 1] {
                let mut changed = key;
                changed[at] ^= 0x01;
                assert_eq!(
                    agrees(&changed, &message, &signature).fails,
                    both,
                    "key {at}"
                );
            }
        }
        // A one-time key signed under a wrong root passes the codeword check and fails the root
        // alone.
        let (param, leaf) = (build::drawn("explain wrong root param"), 5);
        let one_time = OneTimeKey::drawn("explain wrong root", &param, leaf);
        let path = build::drawn_path("explain wrong root");
        let mut wrong_root = one_time.root(&path);
        wrong_root[0] ^= 1;
        let key = leanvm::key_of(&wrong_root, &param);
        let message = labeled_message("explain wrong root message");
        let randomizer = build::search_randomizer(
            &param,
            &wrong_root,
            leaf,
            &message,
            &build::drawn("explain wrong root r"),
            Pattern::CODEWORD,
        );
        let sig = one_time
            .sign_for(&wrong_root, &message, &randomizer, &path)
            .to_bytes();
        assert_eq!(agrees(&key, &message, &sig).fails, root);
    }

    /// A field of another size fails the size alone, and has no trace. The leaf index is read
    /// whenever the signature has its 4 bytes.
    #[test]
    fn another_size_fails_the_size_alone() {
        let (key, message, signature) = signed().remove(2);
        let size = vec![Check::Size];
        let longer = [&signature[..], &[0]].concat();
        for (key, message, signature, leaf) in [
            (
                &key[..KEY_SIZE - 1],
                &message[..],
                &signature[..],
                Some(0xa5c3_7e19),
            ),
            (
                &key[..],
                &message[..MESSAGE_SIZE - 1],
                &signature[..],
                Some(0xa5c3_7e19),
            ),
            (
                &key[..],
                &message[..],
                &signature[..SIGNATURE_SIZE - 1],
                Some(0xa5c3_7e19),
            ),
            (&key[..], &message[..], &longer[..], Some(0xa5c3_7e19)),
            (&key[..], &message[..], &signature[..4], Some(0xa5c3_7e19)),
            (&key[..], &message[..], &signature[..3], None),
            (&key[..], &message[..], &[][..], None),
        ] {
            let explained = agrees(key, message, signature);
            assert_eq!(explained.fails, size);
            assert_eq!(explained.answer(), Answer::Null);
            assert_eq!(explained.trace, None);
            assert_eq!(explained.leaf, leaf);
        }
    }

    /// The leaf and the nodes of a trace are the ones of leanVM's tree. Under a key over the 8
    /// leaves from 8 to 15, the three lowest siblings of a signature are real nodes, which
    /// leanVM's key generation hashed. Each one is what the trace of a signature in the subtree
    /// next to it has there: its leaf at the first level, and its node above.
    #[test]
    fn the_nodes_are_the_ones_of_leanvms_tree() {
        let secret = SecretKey::over(&labeled("explain tree"), 8..=15);
        let key = secret.public_key();
        let signed: Vec<_> = (8..=15)
            .map(|leaf| {
                let message = labeled_message(&format!("explain tree message {leaf}"));
                let signature = secret.sign(&message, leaf);
                let trace = walk(&key, &message, &signature);
                assert_eq!(trace.reached(), leanvm::root_of(&key));
                (signature, trace)
            })
            .collect();
        for (signature, _) in &signed {
            for level in 0..3 {
                // A leaf under the sibling of this level.
                let other = signature.leaf ^ (1 << level);
                let (_, trace) = &signed[(other - 8) as usize];
                let node = match level {
                    0 => trace.leaf,
                    level => trace.nodes[level - 1],
                };
                assert_eq!(
                    signature.path[level], node,
                    "leaf {} level {level}",
                    signature.leaf
                );
            }
        }
    }

    /// No node on the way to the root is the root, at a leaf with nodes on both sides.
    #[test]
    fn no_node_on_the_way_is_the_root() {
        let (key, message, signature) = signed().remove(2);
        let signature = Signature::from_bytes(&signature);
        let trace = walk(&key, &message, &signature);
        assert_eq!(trace.reached(), leanvm::root_of(&key));
        let on_the_way = [&[trace.leaf][..], &trace.nodes[..HEIGHT - 1]].concat();
        assert!(on_the_way.iter().all(|node| *node != trace.reached()));
    }
}
