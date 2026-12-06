//! The `root` suite: inputs that only the comparison of the root rejects, or that a verifier
//! with a wrong comparison accepts.
//!
//! Most of them are a signature that verifies, under a key with another root: one bit of it
//! changed, a value that the verification computes on the way, the root that comes out of a
//! path hashed in another order. The rest have a root of zeros, which a verifier can take for
//! a root that isn't set.

use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::fixtures;
use crate::leanvm::{self, Digest, HEIGHT, KEY_SIZE, Key, N};
use crate::suites::Signed;
use crate::suites::valid::{BASE_LEAVES, Valid, leaf_name};

pub const SUITE: &str = "root";

/// The case of `valid` at leaf 0, which most cases of this suite change. The comparison of the
/// root doesn't depend on the leaf.
const BASE: &str = "leaf_00000000";

/// The cases of `valid` that the families about the path change. The other two base leaves
/// have bit 31 set, so `bit_08` is there for a path whose high half is zeros and whose low
/// half isn't.
const PATH_BASES: [&str; 3] = ["leaf_00000000", "bit_08", "leaf_a5c37e19"];

/// The levels at which the two children of a node are hashed in the other order, from 1 for
/// the parent of the leaf.
const LEVELS_SWAPPED: [usize; 4] = [1, 16, 17, 32];

/// The changes of the `folded_halves` family: the bytes of the root that each one changes, and
/// the bits that it changes in each of them. Each is the same change in both halves of 8 bytes,
/// in the four quarters, or in every byte.
fn folded() -> [(&'static str, Digest); 5] {
    let every = |step: usize, bytes: &[u8]| -> Digest {
        std::array::from_fn(|i| {
            if i % step < bytes.len() {
                bytes[i % step]
            } else {
                0
            }
        })
    };
    [
        ("same_bit_in_both_halves", every(8, &[0x01])),
        (
            "same_bytes_in_both_halves",
            every(8, &[0x4b, 0xd2, 0x17, 0xe8, 0x39, 0xa6, 0x5c, 0xf1]),
        ),
        ("same_bit_in_four_quarters", every(4, &[0x01])),
        (
            "same_bytes_in_four_quarters",
            every(4, &[0x9e, 0x27, 0xb5, 0x6c]),
        ),
        ("same_bit_in_every_byte", every(1, &[0x01])),
    ]
}

/// The key of a signature with another root.
fn with_root(signed: &Signed, root: Digest) -> Key {
    leanvm::key_of(&root, &signed.param())
}

/// The root that the path of a signature gives when the two children of the node of `level`
/// are hashed in the other order.
fn root_with_swap(signed: &Signed, level: usize) -> Digest {
    let (param, leaf, trace) = (signed.param(), signed.leaf(), signed.trace());
    let mut node = match level {
        1 => trace.leaf,
        level => trace.nodes[level - 2],
    };
    for at in level..=HEIGHT {
        let sibling = signed.signature.path[at - 1];
        let right = (leaf >> (at - 1)) & 1 == 1;
        let children = match right != (at == level) {
            true => [sibling, node],
            false => [node, sibling],
        };
        node = leanvm::node(&param, at, (u64::from(leaf) >> at) as u32, &children);
    }
    node
}

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let root = || Meant::Fails(vec![Check::Root]);
    let base = valid.get(BASE);
    let zero_root = with_root(&base.signed, [0; N]);

    // A root of zeros with an input that fails an earlier check. A verifier that leaves the
    // root it computes at zero when it stops early, and then compares, accepts these.
    let not_codeword = Signed::of(&codeword_case(vectors).input);
    let key = with_root(&not_codeword, [0; N]);
    let input = Input::new(
        &key,
        &not_codeword.message,
        &not_codeword.signature.to_bytes(),
    );
    let meant = Meant::Fails(vec![Check::Codeword, Check::Root]);
    let case = Case::new(
        SUITE,
        "zero_root_early_exit",
        "not_codeword",
        Kind::Built,
        meant,
        input,
    );
    vectors.add(case.based_on(&codeword_case(vectors)));

    let signature = base.signed.signature.to_bytes();
    let two_layer = fixtures::two_layer();
    let old_key = leanvm::key_of(&[0; N], &leanvm::param_of(&two_layer.xmss_pubkey));
    let size = || Meant::Fails(vec![Check::Size]);
    for (name, input) in [
        (
            "signature_0000_bytes",
            Input::new(&zero_root, &base.signed.message, &[]),
        ),
        (
            "signature_1555_bytes",
            Input::new(
                &zero_root,
                &base.signed.message,
                &signature[..signature.len() - 1],
            ),
        ),
        (
            "signature_1557_bytes",
            Input::new(
                &zero_root,
                &base.signed.message,
                &[&signature[..], &[0]].concat(),
            ),
        ),
    ] {
        vectors.add(base.changed(SUITE, "zero_root_early_exit", name, size(), input));
    }
    let input = Input::new(&old_key, &two_layer.message, &two_layer.signature);
    let name = format!("signature_{}_bytes", fixtures::TWO_LAYER_SIZE);
    vectors.add(Case::new(
        SUITE,
        "zero_root_early_exit",
        &name,
        Kind::Built,
        size(),
        input,
    ));

    // A root of zeros with a signature that passes every other check.
    for base in valid.bases() {
        let name = format!("zero_root_{}", base.name());
        let input = base.with_key(|key| key[..N].fill(0));
        vectors.add(base.changed(SUITE, "zero_root", &name, root(), input));
    }

    // A key of 32 zero bytes, with a signature under a parameter of zeros. Its digest is a
    // codeword for that parameter, so only the root rejects.
    let zero_param = valid.get("parameter_zeros");
    let input = zero_param.with_key(|key| *key = [0; KEY_SIZE]);
    vectors.add(zero_param.changed(SUITE, "zero_key", "zero_key", root(), input));

    // One changed bit in each byte of the root, at another place in each one, and the two bits
    // at its ends that those leave out. The other two bases have the four bits at the ends.
    for byte in 0..N {
        let name = format!("root_byte_{byte:02}_{}", base.name());
        let input = base.with_key(|key| key[byte] ^= 1 << (byte % 8));
        vectors.add(base.changed(SUITE, "changed_bit", &name, root(), input));
    }
    for base in valid.bases() {
        for (name, byte, bit) in [("root_first_bit", 0, 0x80), ("root_last_bit", N - 1, 0x01)] {
            let name = format!("{name}_{}", base.name());
            let input = base.with_key(|key| key[byte] ^= bit);
            vectors.add(base.changed(SUITE, "changed_bit", &name, root(), input));
        }
    }
    for base in &valid.bases()[1..] {
        for (name, byte, bit) in [("root_byte_00", 0, 0x01), ("root_byte_15", N - 1, 0x80)] {
            let name = format!("{name}_{}", base.name());
            let input = base.with_key(|key| key[byte] ^= bit);
            vectors.add(base.changed(SUITE, "changed_bit", &name, root(), input));
        }
    }

    // The same change in each half or in each quarter of the root. A comparison that folds
    // the difference of the two roots before it tests it accepts these.
    for (name, change) in folded() {
        let input = base.with_key(|key| key[..N].iter_mut().zip(change).for_each(|(a, b)| *a ^= b));
        let name = format!("{name}_{}", base.name());
        vectors.add(base.changed(SUITE, "folded_halves", &name, root(), input));
    }

    for name in PATH_BASES {
        let base = valid.get(name);
        let (signed, trace) = (&base.signed, base.signed.trace());

        // The root that comes out when one node has its children in the other order.
        for level in LEVELS_SWAPPED {
            let name = format!("swapped_children_{level:02}_{}", base.name());
            let key = with_root(signed, root_with_swap(signed, level));
            let input = base.with_key(|other| *other = key);
            vectors.add(base.changed(SUITE, "swapped_children", &name, root(), input));
        }

        // A value on the way to the root, as the root of the key. A verifier that stops at the
        // first node that is the root, or after fewer levels, accepts one of these.
        let mut on_the_way = vec![("leaf_hash".to_string(), trace.leaf)];
        for level in 1..HEIGHT {
            on_the_way.push((format!("node_{level:02}"), trace.nodes[level - 1]));
        }
        on_the_way.push((
            "last_sibling".to_string(),
            signed.signature.path[HEIGHT - 1],
        ));
        for (name, value) in on_the_way {
            let name = format!("{name}_{}", base.name());
            let key = with_root(signed, value);
            let input = base.with_key(|other| *other = key);
            vectors.add(base.changed(SUITE, "value_on_the_way", &name, root(), input));
        }
    }

    for base in valid.bases() {
        // The two halves of the key in each other's place.
        let name = format!("swapped_halves_{}", base.name());
        let input = base.with_key(|key| key.rotate_left(N));
        vectors.add(base.changed(
            SUITE,
            "swapped_halves_of_key",
            &name,
            Meant::Rejected,
            input,
        ));

        // The siblings filled again, under the root of the key. `valid` has the same signature
        // under the root that it reaches.
        let refilled = valid.get(&format!("siblings_filled_again_{}", base.name()));
        let name = format!("under_old_root_{}", refilled.name());
        let input = refilled.with_key(|key| *key = base.signed.key);
        vectors.add(refilled.changed(SUITE, "refilled", &name, root(), input));
    }
    const _: () = assert!(BASE_LEAVES[0] == 0);
}

/// The case of the `codeword` suite at leaf 0 whose digits sum to 132.
fn codeword_case(vectors: &Vectors) -> Case {
    let path = format!("verify/codeword/sum_132_{}", leaf_name(BASE_LEAVES[0]));
    let case = vectors.cases().iter().find(|case| case.path == path);
    case.unwrap_or_else(|| panic!("no case {path}")).clone()
}
