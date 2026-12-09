//! The `root` suite: inputs that only the comparison of the root rejects, or that a verifier
//! with a wrong comparison accepts.
//!
//! Because the message digest `D = Keccak(R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e))` binds `root`,
//! changing `pk.root` on an existing signature also changes `D` and fails the codeword check.
//! To test the root comparison alone, each root-only case is built from a distinct `OneTimeKey`
//! whose chains and path reach `reached_root`, while the public key carries the target
//! `wrong_root` and the randomizer is searched for a codeword under `wrong_root`. Every such
//! case passes the codeword check and fails `Check::Root` alone.

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled_message;
use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::leanvm::{self, Digest, HEIGHT, LeafIndex, N, PublicParam, TARGET_SUM};
use crate::suites::valid::{BASE_LEAVES, Valid, leaf_name};

pub const SUITE: &str = "root";

/// The case of `valid` at leaf 0, which the early-exit size cases change.
const BASE: &str = "leaf_00000000";

/// The leaves of the families about the path: 0, `0x00000100` (`bit_08`), and `0xa5c37e19`.
const PATH_LEAVES: [(&str, LeafIndex); 3] = [
    ("leaf_00000000", 0),
    ("bit_08", 0x0000_0100),
    ("leaf_a5c37e19", 0xa5c3_7e19),
];

/// The levels at which the two children of a node are hashed in the other order, from 1 for
/// the parent of the leaf.
const LEVELS_SWAPPED: [usize; 4] = [1, 16, 17, 32];

/// The changes of the `folded_halves` family for an 18-byte root (`18 = 2 * 9 = 6 * 3 = 18 * 1`):
/// the same change in both 9-byte halves, in all six 3-byte sixths, or in every byte (each has
/// an even number of equal slices, so XOR-folding them gives zero).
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
        ("same_bit_in_both_halves", every(9, &[0x01])),
        (
            "same_bytes_in_both_halves",
            every(9, &[0x4b, 0xd2, 0x17, 0xe8, 0x39, 0xa6, 0x5c, 0xf1, 0x83]),
        ),
        ("same_bit_in_six_sixths", every(3, &[0x01])),
        ("same_bytes_in_six_sixths", every(3, &[0x9e, 0x27, 0xb5])),
        ("same_bit_in_every_byte", every(1, &[0x01])),
    ]
}

/// Builds a signature from a fresh `OneTimeKey` under `param` at `leaf` whose chains and `path`
/// reach `one_time.root(&path)`, while the public key holds `wrong_root` and the randomizer is
/// searched for a codeword under `wrong_root`. Passes codeword and fails `Check::Root` alone.
fn build_with_wrong_root(
    label: &str,
    one_time: &OneTimeKey,
    path: [Digest; HEIGHT],
    wrong_root: Digest,
) -> Input {
    assert_ne!(
        wrong_root,
        one_time.root(&path),
        "{label}: wrong_root equals reached root"
    );
    let param = one_time.param;
    let leaf = one_time.leaf;
    let key = leanvm::key_of(&wrong_root, &param);
    let message = labeled_message(&format!("{label} message"));
    let first = build::drawn(&format!("{label} randomizer"));
    let randomizer = build::search_randomizer(
        &param,
        &wrong_root,
        leaf,
        &message,
        &first,
        Pattern::CODEWORD,
    );
    let signature = one_time.sign_for(&wrong_root, &message, &randomizer, &path);
    Input::new(&key, &message, &signature.to_bytes())
}

/// Draws a fresh `OneTimeKey` and path for `label`, computes `wrong_root` from the reached
/// root, and builds a codeword-passing, root-failing input.
fn built_root_case(
    label: &str,
    param: Option<PublicParam>,
    leaf: LeafIndex,
    wrong_root: impl FnOnce(&OneTimeKey, &[Digest; HEIGHT]) -> Digest,
) -> Input {
    let param = param.unwrap_or_else(|| build::drawn(&format!("{label} parameter")));
    let one_time = OneTimeKey::drawn(label, &param, leaf);
    let path = build::drawn_path(label);
    let wrong = wrong_root(&one_time, &path);
    build_with_wrong_root(label, &one_time, path, wrong)
}

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let root = || Meant::Fails(vec![Check::Root]);
    let base = valid.get(BASE);
    let zero_root = leanvm::key_of(&[0; N], &base.signed.param());

    // A root of zeros with an input that fails an earlier check. A verifier that leaves the
    // root it computes at zero when it stops early, and then compares, accepts these.
    {
        let label = "root not_codeword";
        let param = build::drawn(&format!("{label} parameter"));
        let leaf = BASE_LEAVES[0];
        let one_time = OneTimeKey::drawn(label, &param, leaf);
        let path = build::drawn_path(label);
        let wrong_root = [0; N];
        let key = leanvm::key_of(&wrong_root, &param);
        let message = labeled_message(&format!("{label} message"));
        let first = build::drawn(&format!("{label} randomizer"));
        let randomizer = build::search_randomizer(
            &param,
            &wrong_root,
            leaf,
            &message,
            &first,
            Pattern::sum(TARGET_SUM - 1),
        );
        let signature = one_time.sign_for(&wrong_root, &message, &randomizer, &path);
        let input = Input::new(&key, &message, &signature.to_bytes());
        vectors.add(Case::new(
            SUITE,
            "zero_root_early_exit",
            "not_codeword",
            Kind::Built,
            Meant::Fails(vec![Check::Codeword, Check::Root]),
            input,
        ));
    }

    let signature = base.signed.signature.to_bytes();
    let size = || Meant::Fails(vec![Check::Size]);
    for (name, input) in [
        (
            "signature_0000_bytes",
            Input::new(&zero_root, &base.signed.message, &[]),
        ),
        (
            "signature_1893_bytes",
            Input::new(
                &zero_root,
                &base.signed.message,
                &signature[..signature.len() - 1],
            ),
        ),
        (
            "signature_1895_bytes",
            Input::new(
                &zero_root,
                &base.signed.message,
                &[&signature[..], &[0]].concat(),
            ),
        ),
    ] {
        vectors.add(base.changed(SUITE, "zero_root_early_exit", name, size(), input));
    }

    // A root of zeros with a signature that passes the codeword check.
    for leaf in BASE_LEAVES {
        let name = format!("zero_root_{}", leaf_name(leaf));
        let input = built_root_case(&format!("root {name}"), None, leaf, |_, _| [0; N]);
        vectors.add(Case::new(
            SUITE,
            "zero_root",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }

    // A key of 36 zero bytes, with a codeword under that zero key.
    {
        let input = built_root_case("root zero_key", Some([0; N]), BASE_LEAVES[0], |_, _| [0; N]);
        vectors.add(Case::new(
            SUITE,
            "zero_key",
            "zero_key",
            Kind::Built,
            root(),
            input,
        ));
    }

    // One changed bit in each byte of the root at leaf 0, and the two bits at each end across
    // all three base leaves.
    let leaf0_name = leaf_name(BASE_LEAVES[0]);
    for byte in 0..N {
        let name = format!("root_byte_{byte:02}_{leaf0_name}");
        let input = built_root_case(&format!("root {name}"), None, BASE_LEAVES[0], |ot, path| {
            let mut wrong = ot.root(path);
            wrong[byte] ^= 1 << (byte % 8);
            wrong
        });
        vectors.add(Case::new(
            SUITE,
            "changed_bit",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }
    for leaf in BASE_LEAVES {
        for (prefix, byte, bit) in [("root_first_bit", 0, 0x80), ("root_last_bit", N - 1, 0x01)] {
            let name = format!("{prefix}_{}", leaf_name(leaf));
            let input = built_root_case(&format!("root {name}"), None, leaf, |ot, path| {
                let mut wrong = ot.root(path);
                wrong[byte] ^= bit;
                wrong
            });
            vectors.add(Case::new(
                SUITE,
                "changed_bit",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }
    }
    for leaf in &BASE_LEAVES[1..] {
        for (prefix, byte, bit) in [("root_byte_00", 0, 0x01), ("root_byte_17", N - 1, 0x80)] {
            let name = format!("{prefix}_{}", leaf_name(*leaf));
            let input = built_root_case(&format!("root {name}"), None, *leaf, |ot, path| {
                let mut wrong = ot.root(path);
                wrong[byte] ^= bit;
                wrong
            });
            vectors.add(Case::new(
                SUITE,
                "changed_bit",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }
    }

    // The same change in both 9-byte halves, in all six 3-byte sixths, or in every byte of
    // the root. A comparison that folds the difference of the two roots accepts these.
    for (prefix, change) in folded() {
        let name = format!("{prefix}_{leaf0_name}");
        let input = built_root_case(&format!("root {name}"), None, BASE_LEAVES[0], |ot, path| {
            let mut wrong = ot.root(path);
            wrong.iter_mut().zip(change).for_each(|(a, b)| *a ^= b);
            wrong
        });
        vectors.add(Case::new(
            SUITE,
            "folded_halves",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }

    for (base_name, leaf) in PATH_LEAVES {
        // The root that comes out when one node has its children in the other order.
        for level in LEVELS_SWAPPED {
            let name = format!("swapped_children_{level:02}_{base_name}");
            let input = built_root_case(&format!("root {name}"), None, leaf, |ot, path| {
                ot.root_with_swap(path, level)
            });
            vectors.add(Case::new(
                SUITE,
                "swapped_children",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }

        // A value on the way to the root, as the root of the key. A verifier that stops at the
        // first node that is the root, or after fewer levels, accepts one of these. Each case
        // gets its own `OneTimeKey` so no one-time key opens two digests.
        let names_and_kind: Vec<(String, usize)> = std::iter::once(("leaf_hash".to_string(), 0))
            .chain((1..HEIGHT).map(|level| (format!("node_{level:02}"), level)))
            .chain(std::iter::once(("last_sibling".to_string(), HEIGHT)))
            .collect();
        for (prefix, which) in names_and_kind {
            let name = format!("{prefix}_{base_name}");
            let input = built_root_case(&format!("root {name}"), None, leaf, |ot, path| {
                let (leaf_hash, nodes) = ot.path_trace(path);
                match which {
                    0 => leaf_hash,
                    HEIGHT => path[HEIGHT - 1],
                    level => nodes[level - 1],
                }
            });
            vectors.add(Case::new(
                SUITE,
                "value_on_the_way",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }
    }

    for base in valid.bases() {
        // The two 18-byte halves of the key in each other's place.
        let name = format!("swapped_halves_{}", base.name());
        let input = base.with_key(|key| key.rotate_left(N));
        vectors.add(base.changed(
            SUITE,
            "swapped_halves_of_key",
            &name,
            Meant::Rejected,
            input,
        ));

        // Fresh siblings carried in the signature, under the root reached by an older path.
        let leaf = base.signed.leaf();
        let name = format!("under_old_root_siblings_filled_again_{}", base.name());
        let label = format!("root {name}");
        let param = build::drawn(&format!("{label} parameter"));
        let one_time = OneTimeKey::drawn(&label, &param, leaf);
        let old_path = build::drawn_path(&format!("{label} old"));
        let new_path = build::drawn_path(&format!("{label} new"));
        let old_root = one_time.root(&old_path);
        let input = build_with_wrong_root(&label, &one_time, new_path, old_root);
        vectors.add(Case::new(
            SUITE,
            "refilled",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }
    const _: () = assert!(BASE_LEAVES[0] == 0);
}
