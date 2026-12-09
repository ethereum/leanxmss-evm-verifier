//! The `full_key` suite: what can be signed under leanVM's test key, which is over the 2^32
//! leaves as the key of the spec is.
//!
//! No key of ours is a full one, since building one hashes every one-time key of the tree.
//! leanVM built its test key, and its test signature is at the leaf `0xa5c37e19`. The first
//! sibling of that signature is the leaf hash of `0xa5c37e18`, and the other 31 siblings are
//! the same for both leaves. The seed of the key is public, so the one-time key at
//! `0xa5c37e18` can be computed and signed with, and its signature verifies under leanVM's
//! public key.

use std::array;

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled_message;
use crate::case::{Case, Kind, Meant, Vectors};
use crate::leanvm::{LeafIndex, Message, Randomizer, Seed, from_seed};
use crate::suites::transplant::two_signatures;
use crate::suites::{Base, Signed};

pub const SUITE: &str = "full_key";

/// The leaf next to the one of leanVM's test signature, under the same parent.
const LEAF: LeafIndex = 0xa5c3_7e18;

/// The seed of leanVM's test key, as its tests have it: `S[i] = 37i + 11`.
fn seed() -> Seed {
    array::from_fn(|i| (37 * i + 11) as u8)
}

/// What leanVM's key signs at `leaf` for `message`, without its path: the first randomizer
/// from the signer's own on whose digest is a codeword, and the one-time key.
fn one_time_signature(
    known: &Signed,
    leaf: LeafIndex,
    message: &Message,
) -> (OneTimeKey, Randomizer) {
    let seed = seed();
    let (param, sk_prf) = from_seed::full_param(&seed);
    assert_eq!(param, known.param());
    let root = known.root();
    let one_time = OneTimeKey {
        param,
        leaf,
        starts: from_seed::chain_starts(&param, &seed, leaf),
    };
    let first = from_seed::first_randomizer(&sk_prf, &param, leaf, message);
    let randomizer =
        build::search_randomizer(&param, &root, leaf, message, &first, Pattern::CODEWORD);
    (one_time, randomizer)
}

/// Adds the suite. `known` is leanVM's test signature, as its case under `leanvm/` has it.
pub fn add(vectors: &mut Vectors, known: &Base) {
    let signed = &known.signed;
    let (param, _) = from_seed::full_param(&seed());
    assert_eq!(
        signed.param(),
        param,
        "the parameter of leanVM's test key is the one of its seed over every leaf"
    );
    assert_eq!(signed.leaf(), LEAF + 1);

    // The lines here that stand in for leanVM's signer give leanVM's test signature again: its
    // randomizer and its 72 chain values.
    let (one_time, randomizer) = one_time_signature(signed, signed.leaf(), &signed.message);
    let again = one_time.sign_for(
        &signed.root(),
        &signed.message,
        &randomizer,
        &signed.signature.path,
    );
    assert_eq!(
        again, signed.signature,
        "leanVM's test signature, signed again"
    );

    // The neighbour. Its first sibling is the leaf of leanVM's signature, and the leaf of its
    // own one-time key has to be the first sibling of leanVM's.
    let message = labeled_message("full_key leaf_a5c37e18 message");
    let (one_time, randomizer) = one_time_signature(signed, LEAF, &message);
    assert_eq!(
        one_time.leaf_hash(),
        signed.signature.path[0],
        "the one-time key at {LEAF:#010x} is the one under leanVM's root"
    );
    let mut path = signed.signature.path;
    path[0] = signed.trace().leaf;
    assert_eq!(one_time.key(&path), signed.key);
    let neighbour = Signed {
        key: signed.key,
        message,
        signature: one_time.sign_for(&signed.root(), &message, &randomizer, &path),
    };
    let name = format!("leaf_{LEAF:08x}");
    let case = Case::new(
        SUITE,
        "next_leaf",
        &name,
        Kind::Full,
        Meant::Verifies,
        neighbour.input(),
    );
    vectors.add(case.clone());

    for case in two_signatures(SUITE, known, &Base::of(case)) {
        vectors.add(case);
    }
}
