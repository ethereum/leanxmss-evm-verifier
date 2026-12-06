//! The `tampered` suite: a signature that verifies, with a change to one part of the input.
//!
//! A verifier that leaves a part out of a hash, or reads only some of its bytes, accepts one of
//! these. The changes to the randomizer, the message and the parameter change the digest, so
//! such a case fails the codeword check and the root at once. The changes to a chain value and
//! to a sibling keep the digest, and only the root rejects them.

use crate::build::{self, Pattern};
use crate::bytes::labeled;
use crate::case::{Meant, Vectors};
use crate::explain::Check;
use crate::leanvm::{CHAINS, HEIGHT, LeafIndex, N, SecretKey};
use crate::suites::valid::Valid;
use crate::suites::{Base, ENDS, flip_end};

pub const SUITE: &str = "tampered";

/// The chains whose value is changed: the first two, the two in the middle, and the last
/// seven. The two-layer scheme had 58 chains, so 58 to 63 are the new ones, and a leaf hash
/// over fewer than 64 ends leaves them out.
const CHAINS_CHANGED: [usize; 11] = [0, 1, 31, 32, 57, 58, 59, 60, 61, 62, 63];

/// The levels whose sibling is changed, from 1 for the sibling of the leaf to 32 for the
/// sibling under the root: the ends, and both sides of the middle, where the two-layer scheme
/// went from one tree to the other.
const LEVELS_CHANGED: [usize; 7] = [1, 2, 15, 16, 17, 31, 32];

/// The leaves of another range with the leaf of a base in it, for the key of the same seed
/// over that range.
fn other_range(leaf: LeafIndex) -> (LeafIndex, LeafIndex) {
    match leaf.checked_add(1) {
        Some(next) => (leaf, next),
        None => (leaf - 1, leaf),
    }
}

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let root = || Meant::Fails(vec![Check::Root]);
    for base in valid.bases() {
        let leaf = base.signed.leaf();
        let mut add = |family: &str, name: String, meant: Meant, input| {
            let name = format!("{name}_{}", base.name());
            vectors.add(base.changed(SUITE, family, &name, meant, input));
        };

        // What the digest hashes besides the index: the randomizer, the message and the
        // parameter.
        for (end, last) in ENDS {
            let input = base.with_signature(|s| flip_end(&mut s.randomizer, last));
            add(
                "randomizer_bit",
                format!("randomizer_{end}"),
                Meant::Rejected,
                input,
            );
            let input = base.with_message(|message| flip_end(message, last));
            add(
                "message_bit",
                format!("message_{end}"),
                Meant::Rejected,
                input,
            );
            let input = base.with_key(|key| flip_end(&mut key[N..], last));
            add(
                "parameter_bit",
                format!("parameter_{end}"),
                Meant::Rejected,
                input,
            );
        }

        // The next randomizer whose digest is a codeword too. The chains are then walked by
        // the digits of another digest, and the codeword check has nothing to say.
        let signed = &base.signed;
        let next = u128::from_le_bytes(signed.signature.randomizer).wrapping_add(1);
        let randomizer = build::search_randomizer(
            &signed.param(),
            leaf,
            &signed.message,
            &next.to_le_bytes(),
            Pattern::CODEWORD,
        );
        let input = base.with_signature(|s| s.randomizer = randomizer);
        add(
            "other_codeword",
            "other_codeword".to_string(),
            root(),
            input,
        );

        for chain in CHAINS_CHANGED {
            for (end, last) in ENDS {
                let input = base.with_signature(|s| flip_end(&mut s.values[chain], last));
                let name = format!("chain_{chain:02}_{end}");
                add("chain_value_bit", name, root(), input);
            }
        }

        for level in LEVELS_CHANGED {
            for (end, last) in ENDS {
                let input = base.with_signature(|s| flip_end(&mut s.path[level - 1], last));
                let name = format!("sibling_{level:02}_{end}");
                add("sibling_bit", name, root(), input);
            }
        }
        let input = base.with_signature(|s| s.path[HEIGHT - 1] = [0; N]);
        add(
            "sibling_bit",
            "last_sibling_zeros".to_string(),
            root(),
            input,
        );

        // The same signature under two other keys, and for another message.
        let other = other_key(base, "other seed", (leaf, leaf));
        add(
            "other_key",
            "other_seed".to_string(),
            Meant::Rejected,
            base.with_key(|key| *key = other),
        );
        let other = other_key(base, "key", other_range(leaf));
        add(
            "other_key",
            "other_range".to_string(),
            Meant::Rejected,
            base.with_key(|key| *key = other),
        );
        let message = labeled(&format!("tampered other message {}", base.name()));
        let input = base.with_message(|other| *other = message);
        add(
            "other_message",
            "other_message".to_string(),
            Meant::Rejected,
            input,
        );
    }
    const _: () = assert!(CHAINS == 64 && HEIGHT == 32);
}

/// The public key of the seed that `what` names for a base, over a range of leaves. With
/// `key` it is the seed of the base's own key, as the `valid` suite labels it.
fn other_key(base: &Base, what: &str, (first, last): (LeafIndex, LeafIndex)) -> [u8; 32] {
    let seed = labeled(&format!("valid {} {what}", base.name()));
    SecretKey::over(&seed, first..=last).public_key()
}
