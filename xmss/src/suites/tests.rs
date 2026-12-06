//! Tests over the suites: what must exist, and that each case is what its name says.
//!
//! The expectations are written here, and not taken from the code that makes the cases: the
//! suites and their families, and for each family its names, its leaves and its changes. Each
//! case is then read back from its bytes. A count of cases per family wouldn't do: a generator
//! that writes one leaf under 32 names, or one changed bit under two, has the right counts.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use super::Signed;
use super::valid::Arms;
use crate::case::{Case, Input, Kind, Vectors};
use crate::explain::Check::{self, Codeword, Root, Size};
use crate::fixtures;
use crate::leanvm::{self, Answer, Digest, HEIGHT, LeafIndex, N, SIGNATURE_SIZE};

/// Every case and file of a run, made once for all the tests.
pub fn shared() -> &'static Vectors {
    static ALL: OnceLock<Vectors> = OnceLock::new();
    ALL.get_or_init(|| super::all(&crate::vectors_dir()))
}

/// The three cases of `valid` that most families change, with their leaves.
const BASES: [(&str, LeafIndex); 3] = [
    ("leaf_00000000", 0),
    ("leaf_ffffffff", 0xffff_ffff),
    ("leaf_a5c37e19", 0xa5c3_7e19),
];

/// The cases that the families about the path change. The second is `0x00000100`.
const PATH_BASES: [&str; 3] = ["leaf_00000000", "bit_08", "leaf_a5c37e19"];

const LEANVMS: &str = "leanvm/xmss/verify/verify_valid";

fn case(path: &str) -> &'static Case {
    let found = shared().cases().iter().find(|case| case.path == path);
    found.unwrap_or_else(|| panic!("no case {path}"))
}

fn valid(name: &str) -> &'static Case {
    case(&format!("verify/valid/{name}"))
}

fn name(case: &Case) -> &str {
    case.path.rsplit('/').next().unwrap()
}

/// The case that `case` is a change of.
fn base(case: &Case) -> &'static Case {
    self::case(
        case.base
            .as_deref()
            .unwrap_or_else(|| panic!("{} has no base", case.path)),
    )
}

fn signed(case: &Case) -> Signed {
    Signed::of(&case.input)
}

fn fails(case: &Case) -> Vec<Check> {
    case.input.explain().fails
}

/// The name of a case without the name of its base at the end, when it ends with one of
/// `bases`.
fn change_of<'a>(case: &'a Case, bases: &[&str]) -> (&'a str, &'static Case) {
    let base = base(case);
    let base_name = name(base);
    assert!(
        bases.contains(&base_name),
        "{} is a change of {base_name}",
        case.path
    );
    let change = name(case)
        .strip_suffix(base_name)
        .and_then(|rest| rest.strip_suffix('_'));
    (
        change.unwrap_or_else(|| panic!("{} isn't named after {base_name}", case.path)),
        base,
    )
}

/// A part of an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    Root,
    Param,
    Message,
    Index,
    Randomizer,
    /// The value of a chain.
    Value(usize),
    /// The sibling of a level, from 1 for the one of the leaf.
    Sibling(usize),
}

/// Where the parts are in `key ‖ message ‖ signature`.
const MESSAGE_AT: usize = 32;
const INDEX_AT: usize = 64;
const RANDOMIZER_AT: usize = 68;
const VALUES_AT: usize = 84;
const PATH_AT: usize = 1108;
const END: usize = 1620;

fn part_at(offset: usize) -> Part {
    match offset {
        0..16 => Part::Root,
        16..MESSAGE_AT => Part::Param,
        MESSAGE_AT..INDEX_AT => Part::Message,
        INDEX_AT..RANDOMIZER_AT => Part::Index,
        RANDOMIZER_AT..VALUES_AT => Part::Randomizer,
        VALUES_AT..PATH_AT => Part::Value((offset - VALUES_AT) / 16),
        PATH_AT..END => Part::Sibling((offset - PATH_AT) / 16 + 1),
        _ => panic!("no byte {offset}"),
    }
}

/// The key, the message and the signature in a row, which have to have their sizes.
fn whole(input: &Input) -> Vec<u8> {
    let whole = [&input.key[..], &input.message, &input.signature].concat();
    assert_eq!(whole.len(), END);
    whole
}

/// The bytes that differ between a case and its base, each with the bits that differ in it.
fn changed_bits(case: &Case) -> Vec<(usize, u8)> {
    let (old, new) = (whole(&base(case).input), whole(&case.input));
    let differ = (0..END).filter(|&i| old[i] != new[i]);
    differ.map(|i| (i, old[i] ^ new[i])).collect()
}

/// The parts that differ between a case and its base.
fn changed_parts(case: &Case) -> Vec<Part> {
    let parts: BTreeSet<Part> = changed_bits(case)
        .iter()
        .map(|(at, _)| part_at(*at))
        .collect();
    parts.into_iter().collect()
}

/// The two changes that a case with one changed bit makes to a part of `size` bytes at `at`:
/// the low bit of its first byte, and the high bit of its last byte.
fn end_of(change: &str, prefix: &str, at: usize, size: usize) -> Option<Vec<(usize, u8)>> {
    match change.strip_prefix(prefix)? {
        "_first_byte" => Some(vec![(at, 0x01)]),
        "_last_byte" => Some(vec![(at + size - 1, 0x80)]),
        _ => None,
    }
}

/// The root that a signature reaches, with the two children of the node of `swapped` hashed in
/// the other order. With no such level it is the root of a verification, written again here.
fn folded(signed: &Signed, swapped: Option<usize>) -> Digest {
    let (param, leaf) = (signed.param(), u64::from(signed.leaf()));
    let mut node = signed.trace().leaf;
    for level in 1..=HEIGHT {
        let sibling = signed.signature.path[level - 1];
        let mut children = [node, sibling];
        if (leaf >> (level - 1)) % 2 == 1 {
            children.reverse();
        }
        if swapped == Some(level) {
            children.reverse();
        }
        node = leanvm::node(&param, level, (leaf >> level) as u32, &children);
    }
    node
}

/// The suites, and the families of each, in the order of `cases.json`.
const FAMILIES: [(&str, &[&str]); 10] = [
    ("leanvm", &["valid", "changed_byte", "digit_sum"]),
    (
        "valid",
        &[
            "bit",
            "all_but_bit",
            "low_ones",
            "high_ones",
            "named",
            "drawn",
            "arms_leaf0",
            "range",
            "top_split",
            "unusual_bytes",
            "zero_in_root",
            "digest_byte",
            "from_starts",
            "refilled",
        ],
    ),
    ("leaf_index", &["changed_bit", "reversed_bytes"]),
    (
        "codeword",
        &[
            "off_by_one",
            "bit_of_sum",
            "low_bits_of_sum",
            "old_target",
            "steps",
            "wrong_constant",
        ],
    ),
    (
        "tampered",
        &[
            "randomizer_bit",
            "message_bit",
            "parameter_bit",
            "other_codeword",
            "chain_value_bit",
            "sibling_bit",
            "other_key",
            "other_message",
        ],
    ),
    (
        "transplant",
        &[
            "walked_chain",
            "swapped_chain_values",
            "swapped_siblings",
            "two_signatures",
        ],
    ),
    (
        "root",
        &[
            "zero_root_early_exit",
            "zero_root",
            "zero_key",
            "changed_bit",
            "folded_halves",
            "swapped_children",
            "value_on_the_way",
            "swapped_halves_of_key",
            "refilled",
        ],
    ),
    (
        "length",
        &["shorter", "longer", "old_size", "key_or_message"],
    ),
    ("degenerate", &["same_byte"]),
    ("full_key", &["next_leaf", "two_signatures"]),
];

/// The names of the cases of each family of ours, which say what must exist. The families of
/// `valid` whose names don't follow from a rule are in the tests of that suite.
fn expected_names() -> BTreeMap<(&'static str, &'static str), Vec<String>> {
    let mut names: BTreeMap<(&str, &str), Vec<String>> = BTreeMap::new();
    let mut add =
        |suite, family, name: String| names.entry((suite, family)).or_default().push(name);
    let bases = BASES.map(|(name, _)| name);
    let ends = ["first_byte", "last_byte"];

    for k in 0..32 {
        add("valid", "bit", format!("bit_{k:02}"));
        add("valid", "all_but_bit", format!("all_but_bit_{k:02}"));
        add("valid", "drawn", format!("drawn_{k:02}"));
    }
    for k in 2..=30 {
        add("valid", "low_ones", format!("low_ones_{k:02}"));
        add("valid", "high_ones", format!("high_ones_{k:02}"));
    }
    for leaf in [
        "00000000", "ffffffff", "a5c37e19", "55555555", "aaaaaaaa", "5a5a5a5a", "a5a5a5a5",
        "00ff00ff", "ff00ff00", "01020304", "12345678", "deadbeef", "00000180", "00018000",
        "01800000", "80000001",
    ] {
        add("valid", "named", format!("leaf_{leaf}"));
    }
    (0..16).for_each(|i| add("valid", "range", format!("range_{i:02}")));
    (0..2).for_each(|i| add("valid", "top_split", format!("top_split_{i}")));
    for name in [
        "randomizer_zeros",
        "randomizer_ones",
        "message_zeros",
        "message_ones",
        "chain_values_zeros",
        "siblings_zeros",
        "last_sibling_zeros",
        "siblings_equal_to_nodes",
        "parameter_zeros",
        "parameter_ones",
        "all_ones",
    ] {
        add("valid", "unusual_bytes", name.to_string());
    }
    add("valid", "zero_in_root", "root_first_byte_zero".to_string());
    add("valid", "zero_in_root", "root_last_byte_zero".to_string());
    add("valid", "digest_byte", "digest_byte_40".to_string());
    for base in bases {
        add("valid", "from_starts", format!("from_starts_{base}"));
        add("valid", "refilled", format!("siblings_filled_again_{base}"));
    }

    for base in bases {
        (0..32).for_each(|k| add("leaf_index", "changed_bit", format!("bit_{k:02}_{base}")));
    }
    add(
        "leaf_index",
        "reversed_bytes",
        "reversed_leaf_01020304".to_string(),
    );

    let three = ["leaf_00000000", "leaf_ffffffff", "leaf_a5c37e19"];
    let two = ["leaf_00000000", "leaf_a5c37e19"];
    for (family, sums, leaves) in [
        ("off_by_one", &[132, 134][..], &three[..]),
        ("bit_of_sum", &[135, 129, 141], &two),
        ("low_bits_of_sum", &[69, 101, 117], &two),
        ("old_target", &[106], &two),
        ("steps", &[59], &two),
        ("wrong_constant", &[85], &two),
    ] {
        for sum in sums {
            leaves
                .iter()
                .for_each(|leaf| add("codeword", family, format!("sum_{sum:03}_{leaf}")));
        }
    }
    two.iter()
        .for_each(|leaf| add("codeword", "old_target", format!("old_codeword_{leaf}")));

    for base in bases {
        for end in ends {
            add(
                "tampered",
                "randomizer_bit",
                format!("randomizer_{end}_{base}"),
            );
            add("tampered", "message_bit", format!("message_{end}_{base}"));
            add(
                "tampered",
                "parameter_bit",
                format!("parameter_{end}_{base}"),
            );
        }
        add(
            "tampered",
            "other_codeword",
            format!("other_codeword_{base}"),
        );
        for chain in [0, 1, 31, 32, 57, 58, 59, 60, 61, 62, 63] {
            for end in ends {
                add(
                    "tampered",
                    "chain_value_bit",
                    format!("chain_{chain:02}_{end}_{base}"),
                );
            }
        }
        for level in [1, 2, 15, 16, 17, 31, 32] {
            for end in ends {
                add(
                    "tampered",
                    "sibling_bit",
                    format!("sibling_{level:02}_{end}_{base}"),
                );
            }
        }
        add(
            "tampered",
            "sibling_bit",
            format!("last_sibling_zeros_{base}"),
        );
        add("tampered", "other_key", format!("other_seed_{base}"));
        add("tampered", "other_key", format!("other_range_{base}"));
        add("tampered", "other_message", format!("other_message_{base}"));
    }

    for base in bases {
        for digit in 0..3 {
            add(
                "transplant",
                "walked_chain",
                format!("next_step_digit_{digit}_{base}"),
            );
        }
        for digit in 0..2 {
            add(
                "transplant",
                "walked_chain",
                format!("end_digit_{digit}_{base}"),
            );
        }
        for digit in 1..=3 {
            let name = format!("step_before_digit_{digit}_from_starts_{base}");
            add("transplant", "walked_chain", name);
        }
        for (a, b) in [("00", "01"), ("00", "63"), ("31", "32")] {
            add(
                "transplant",
                "swapped_chain_values",
                format!("chains_{a}_{b}_{base}"),
            );
        }
        for (a, b) in [("01", "02"), ("16", "17"), ("31", "32")] {
            add(
                "transplant",
                "swapped_siblings",
                format!("siblings_{a}_{b}_{base}"),
            );
        }
    }
    let moved = ["path", "chain_values", "randomizer", "index"];
    for (suite, a, b) in [
        ("transplant", "range_00", "range_01"),
        ("transplant", "top_split_0", "top_split_1"),
        ("full_key", "verify_valid", "leaf_a5c37e18"),
    ] {
        for (into, from) in [(a, b), (b, a)] {
            for part in moved {
                add(
                    suite,
                    "two_signatures",
                    format!("{part}_of_{from}_in_{into}"),
                );
            }
        }
    }
    add("full_key", "next_leaf", "leaf_a5c37e18".to_string());

    add("root", "zero_root_early_exit", "not_codeword".to_string());
    for size in ["0000", "1555", "1557", "2404"] {
        add(
            "root",
            "zero_root_early_exit",
            format!("signature_{size}_bytes"),
        );
    }
    add("root", "zero_key", "zero_key".to_string());
    (0..16).for_each(|byte| {
        add(
            "root",
            "changed_bit",
            format!("root_byte_{byte:02}_{}", bases[0]),
        )
    });
    for base in bases {
        add("root", "zero_root", format!("zero_root_{base}"));
        add("root", "changed_bit", format!("root_first_bit_{base}"));
        add("root", "changed_bit", format!("root_last_bit_{base}"));
        add(
            "root",
            "swapped_halves_of_key",
            format!("swapped_halves_{base}"),
        );
        add(
            "root",
            "refilled",
            format!("under_old_root_siblings_filled_again_{base}"),
        );
    }
    for base in &bases[1..] {
        add("root", "changed_bit", format!("root_byte_00_{base}"));
        add("root", "changed_bit", format!("root_byte_15_{base}"));
    }
    for name in [
        "same_bit_in_both_halves",
        "same_bytes_in_both_halves",
        "same_bit_in_four_quarters",
        "same_bytes_in_four_quarters",
        "same_bit_in_every_byte",
    ] {
        add("root", "folded_halves", format!("{name}_{}", bases[0]));
    }
    for base in PATH_BASES {
        for level in [1, 16, 17, 32] {
            add(
                "root",
                "swapped_children",
                format!("swapped_children_{level:02}_{base}"),
            );
        }
        add("root", "value_on_the_way", format!("leaf_hash_{base}"));
        (1..=31).for_each(|l| add("root", "value_on_the_way", format!("node_{l:02}_{base}")));
        add("root", "value_on_the_way", format!("last_sibling_{base}"));
    }

    add("length", "shorter", "without_last_byte".to_string());
    add("length", "shorter", "without_last_sibling".to_string());
    for added in ["0001", "0016", "0032", "0256", "0848", "1556"] {
        add("length", "longer", format!("more_{added}_zeros"));
        add("length", "longer", format!("more_{added}_ones"));
    }
    add("length", "longer", "signature_twice".to_string());
    add("length", "old_size", "two_layer".to_string());
    add("length", "old_size", "two_layer_first_1556".to_string());
    for name in [
        "key_31_bytes",
        "key_33_bytes",
        "message_31_bytes",
        "message_33_bytes",
    ] {
        add("length", "key_or_message", name.to_string());
    }
    add("length", "key_or_message", "empty_signature".to_string());
    add("degenerate", "same_byte", "zeros".to_string());
    add("degenerate", "same_byte", "ones".to_string());
    names
}

/// The suites and the families are the expected ones, in order, and each family of ours has
/// the cases that its row above names, at `verify/<suite>/<name>`.
#[test]
fn the_suites_have_their_families_and_their_cases() {
    let mut found: Vec<(&str, Vec<&str>)> = Vec::new();
    let mut names: BTreeMap<(&str, &str), Vec<String>> = BTreeMap::new();
    for case in shared().cases() {
        let (suite, family) = (case.suite.as_str(), case.family.as_str());
        if found.last().is_none_or(|(last, _)| *last != suite) {
            assert!(
                found.iter().all(|(other, _)| *other != suite),
                "{suite} is in two places"
            );
            found.push((suite, Vec::new()));
        }
        let families = &mut found.last_mut().unwrap().1;
        if families.last() != Some(&family) {
            assert!(
                !families.contains(&family),
                "{suite}/{family} is in two places"
            );
            families.push(family);
        }
        if suite != "leanvm" {
            assert_eq!(case.path, format!("verify/{suite}/{}", name(case)));
            names
                .entry((suite, family))
                .or_default()
                .push(name(case).to_string());
        }
    }
    let expected: Vec<(&str, Vec<&str>)> = FAMILIES
        .iter()
        .map(|(suite, families)| (*suite, families.to_vec()))
        .collect();
    assert_eq!(found, expected);

    // The cases at leaf 0 that take the arms are as many as the digests need.
    let arms = names.remove(&("valid", "arms_leaf0")).unwrap();
    let numbered: Vec<String> = (0..arms.len())
        .map(|i| format!("arms_leaf0_{i:02}"))
        .collect();
    assert_eq!(arms, numbered);
    for (family, mut expected) in expected_names() {
        let mut found = names.remove(&family).unwrap_or_default();
        found.sort();
        expected.sort();
        assert_eq!(found, expected, "{family:?}");
    }
    assert_eq!(names.into_keys().collect::<Vec<_>>(), []);
}

/// Every case of `valid`, the signature under leanVM's key in `full_key` and leanVM's own valid
/// case verify. Every other case has the output `false` or `null`.
#[test]
fn only_the_valid_cases_verify() {
    for case in shared().cases() {
        let verifies = matches!(
            (case.suite.as_str(), case.family.as_str()),
            ("valid", _) | ("full_key", "next_leaf") | ("leanvm", "valid")
        );
        assert_eq!(
            case.input.verify() == Answer::True,
            verifies,
            "{}",
            case.path
        );
        assert_eq!(fails(case).is_empty(), verifies, "{}", case.path);
    }
}

/// The leaves of the families of `valid` with one case per leaf, read from the signatures.
#[test]
fn the_leaves_of_the_valid_families() {
    let leaf = |name: &str| signed(valid(name)).leaf();
    for k in 0..32 {
        assert_eq!(leaf(&format!("bit_{k:02}")), 1 << k);
        assert_eq!(leaf(&format!("all_but_bit_{k:02}")), u32::MAX ^ (1 << k));
    }
    for k in 2..=30 {
        assert_eq!(u64::from(leaf(&format!("low_ones_{k:02}"))), (1 << k) - 1);
        assert_eq!(
            u64::from(leaf(&format!("high_ones_{k:02}"))),
            (1 << 32) - (1 << k)
        );
    }
    let mut single = Vec::new();
    for case in shared().cases().iter().filter(|case| case.suite == "valid") {
        let leaf = signed(case).leaf();
        match case.family.as_str() {
            "named" | "from_starts" => {
                let leaf_name = name(case).rsplit('_').next().unwrap();
                assert_eq!(format!("{leaf:08x}"), leaf_name, "{}", case.path);
            }
            "arms_leaf0" => assert_eq!(leaf, 0),
            _ => {}
        }
        if [
            "bit",
            "all_but_bit",
            "low_ones",
            "high_ones",
            "named",
            "drawn",
        ]
        .contains(&case.family.as_str())
        {
            assert_eq!(case.kind, Kind::Pruned);
            single.push((leaf, case.input.key.clone()));
        }
    }
    // A leaf is in one of those families, and each of their cases has a key of its own.
    let leaves: BTreeSet<_> = single.iter().map(|(leaf, _)| *leaf).collect();
    let keys: BTreeSet<_> = single.iter().map(|(_, key)| key.clone()).collect();
    assert_eq!((leaves.len(), keys.len()), (170, 170));
    // The leaves at the edges of the bottom trees of the two-layer scheme, where a verifier
    // that still splits the index in two halves shows.
    for edge in [
        0x0001_0000,
        0x0000_ffff,
        0x0001_ffff,
        0xffff_0000,
        0xfffe_ffff,
    ] {
        assert!(leaves.contains(&edge), "{edge:#010x}");
    }
    // The drawn leaves have each bit of the index both ways.
    let drawn: Vec<_> = (0..32).map(|i| leaf(&format!("drawn_{i:02}"))).collect();
    for bit in 0..32 {
        let set = drawn.iter().filter(|leaf| *leaf >> bit & 1 == 1).count();
        assert!((1..32).contains(&set), "bit {bit}");
    }
}

/// The cases under a key over a range: 16 leaves of the first 2^16 with the first two and the
/// last, and the two leaves on each side of the middle of the tree.
#[test]
fn the_keys_over_a_range() {
    let range: Vec<_> = (0..16).map(|i| valid(&format!("range_{i:02}"))).collect();
    let leaves: Vec<_> = range.iter().map(|case| signed(case).leaf()).collect();
    assert!(leaves.is_sorted() && leaves.iter().collect::<BTreeSet<_>>().len() == 16);
    assert_eq!((leaves[0], leaves[1], leaves[15]), (0, 1, 0xffff));
    assert!(
        range
            .iter()
            .all(|case| case.input.key == range[0].input.key)
    );
    assert!(range.iter().all(|case| case.kind == Kind::Range));
    // The 16 lowest siblings are nodes of the key's tree. Two signatures have the same sibling
    // from the level where their leaves are under one node, and below it the sibling of one is
    // a node of the other where the two paths meet.
    for (a, b) in [(0, 1), (0, 15), (7, 8)] {
        let (a, b) = (signed(range[a]), signed(range[b]));
        let mut met = false;
        for level in 1..=HEIGHT {
            let (above_a, above_b) = (a.leaf() >> (level - 1), b.leaf() >> (level - 1));
            let same = a.signature.path[level - 1] == b.signature.path[level - 1];
            assert_eq!(same, above_a == above_b, "level {level}");
            if above_a ^ 1 == above_b {
                let node = match level {
                    1 => b.trace().leaf,
                    level => b.trace().nodes[level - 2],
                };
                assert_eq!(a.signature.path[level - 1], node, "level {level}");
                met = true;
            }
        }
        assert!(met);
    }

    let top: Vec<_> = (0..2)
        .map(|i| signed(valid(&format!("top_split_{i}"))))
        .collect();
    assert_eq!((top[0].leaf(), top[1].leaf()), (0x7fff_ffff, 0x8000_0000));
    assert_eq!(top[0].key, top[1].key);
    // Their paths have no sibling in common, and the last sibling of each is the node above
    // the other.
    for level in 1..=HEIGHT {
        assert_ne!(
            top[0].signature.path[level - 1],
            top[1].signature.path[level - 1]
        );
    }
    assert_eq!(top[0].signature.path[31], top[1].trace().nodes[30]);
    assert_eq!(top[1].signature.path[31], top[0].trace().nodes[30]);
}

/// Each of the 64 chains is at each of the 4 digits in a case that verifies at leaf 0, and in
/// one at another leaf. Each `arms_leaf0` case takes an arm that leaf 0 didn't have before it.
#[test]
fn the_256_arms_are_taken_at_leaf_0_and_elsewhere() {
    let (mut at_zero, mut elsewhere) = (Arms::default(), Arms::default());
    let mut pruned_at_zero = Arms::default();
    pruned_at_zero.take(&signed(valid("leaf_00000000")).trace().digits);
    for case in shared().cases().iter().filter(|case| case.suite == "valid") {
        let signed = signed(case);
        let digits = signed.trace().digits;
        match signed.leaf() {
            0 => at_zero.take(&digits),
            _ => elsewhere.take(&digits),
        };
        if case.family == "arms_leaf0" {
            assert!(
                pruned_at_zero.take(&digits) > 0,
                "{} takes no new arm",
                case.path
            );
        }
    }
    assert!(at_zero.all() && elsewhere.all() && pruned_at_zero.all());
}

/// The built cases of `valid` have the bytes that their name says, at their leaf.
#[test]
fn the_built_cases_of_valid() {
    let (zeros, ones) = ([0x00; N], [0xff; N]);
    let get = |name: &str| {
        let case = valid(name);
        assert_eq!(case.kind, Kind::Built, "{name}");
        signed(case)
    };
    let at = |name: &str, leaf: LeafIndex| {
        let signed = get(name);
        assert_eq!(signed.leaf(), leaf, "{name}");
        signed
    };
    let (first, last) = (0, 0xffff_ffff);
    assert_eq!(at("randomizer_zeros", first).signature.randomizer, zeros);
    assert_eq!(at("randomizer_ones", last).signature.randomizer, ones);
    assert_eq!(at("message_zeros", first).message, [0x00; 32]);
    assert_eq!(at("message_ones", last).message, [0xff; 32]);
    assert_eq!(
        at("chain_values_zeros", first).signature.values,
        [zeros; 64]
    );
    assert_eq!(at("siblings_zeros", first).signature.path, [zeros; 32]);
    let path = at("last_sibling_zeros", first).signature.path;
    assert!(path[31] == zeros && path[..31].iter().all(|sibling| *sibling != zeros));
    assert_eq!(at("parameter_zeros", first).param(), zeros);
    assert_eq!(at("parameter_ones", last).param(), ones);

    let all = at("all_ones", last);
    assert_eq!(all.input().signature, [0xff; SIGNATURE_SIZE]);
    assert_eq!(all.param(), ones);
    assert_ne!(all.message, [0xff; 32]);

    let equal = at("siblings_equal_to_nodes", 0xa5c3_7e19);
    let trace = equal.trace();
    assert_eq!(equal.signature.path[0], trace.leaf);
    for level in 1..HEIGHT {
        assert_eq!(equal.signature.path[level], trace.nodes[level - 1]);
    }

    let zero = at("root_first_byte_zero", first).key;
    assert!(zero[0] == 0 && zero[15] != 0);
    let zero = at("root_last_byte_zero", first).key;
    assert!(zero[15] == 0 && zero[0] != 0);

    // A byte of the digest whose last digit is 1 and whose other three are 0.
    assert!(at("digest_byte_40", first).trace().digest.contains(&0x40));

    for (base_name, _) in BASES {
        // New siblings, under the root that they reach.
        let case = valid(&format!("siblings_filled_again_{base_name}"));
        assert_eq!(base(case).path, valid(base_name).path);
        let mut parts = vec![Part::Root];
        parts.extend((1..=32).map(Part::Sibling));
        assert_eq!(changed_parts(case), parts);
        assert_eq!(case.kind, Kind::Built);
    }
}

/// Each case of `leaf_index` is its base with one bit of its index changed, or with the bytes
/// of its index reversed.
#[test]
fn the_cases_of_leaf_index() {
    let bases = BASES.map(|(name, _)| name);
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.suite == "leaf_index")
    {
        assert_eq!(changed_parts(case), [Part::Index], "{}", case.path);
        assert!(fails(case).contains(&Root));
        let leaf = signed(case).leaf();
        match case.family.as_str() {
            "changed_bit" => {
                let (change, base) = change_of(case, &bases);
                let bit: u32 = change.strip_prefix("bit_").unwrap().parse().unwrap();
                assert_eq!(leaf, signed(base).leaf() ^ (1 << bit), "{}", case.path);
            }
            _ => {
                let (_, base) = change_of(case, &["leaf_01020304"]);
                assert_eq!((signed(base).leaf(), leaf), (0x0102_0304, 0x0403_0201));
            }
        }
    }
}

/// Each case of `codeword` has a digest whose digits sum to what its name says, at its leaf,
/// and fails nothing but the codeword check.
#[test]
fn the_cases_of_codeword() {
    let mut count = 0;
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.suite == "codeword")
    {
        count += 1;
        assert_eq!(fails(case), [Codeword], "{}", case.path);
        assert_eq!((case.kind, &case.base), (Kind::Built, &None));
        let (signed, name) = (signed(case), name(case));
        let trace = signed.trace();
        assert_eq!(trace.reached(), leanvm::root_of(&signed.key));
        let (what, leaf) = name.rsplit_once("_leaf_").unwrap();
        assert_eq!(format!("{:08x}", signed.leaf()), leaf, "{name}");
        match what.strip_prefix("sum_") {
            Some(sum) => assert_eq!(trace.sum, sum.parse::<usize>().unwrap(), "{name}"),
            None => {
                // A codeword of the two-layer scheme.
                assert_eq!(what, "old_codeword");
                assert_eq!(trace.digits[58..], [0; 6]);
                assert_eq!(trace.sum, 106);
            }
        }
        assert_ne!(trace.sum, 133);
    }
    assert_eq!(count, 26);
}

/// Each case of `tampered` differs from its base in the one bit, or in the one part, that its
/// name says.
#[test]
fn the_cases_of_tampered() {
    let bases = BASES.map(|(name, _)| name);
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.suite == "tampered")
    {
        let (change, base) = change_of(case, &bases);
        let path = &case.path;
        let bits = changed_bits(case);
        let one_bit = |prefix: &str, at: usize, size: usize| {
            let expected = end_of(change, prefix, at, size);
            assert_eq!(Some(&bits), expected.as_ref(), "{path}");
        };
        // A change to what the digest hashes fails both checks, and any other the root alone.
        let both = vec![Codeword, Root];
        match case.family.as_str() {
            "randomizer_bit" => {
                one_bit("randomizer", RANDOMIZER_AT, 16);
                assert_eq!(fails(case), both, "{path}");
            }
            "message_bit" => {
                one_bit("message", MESSAGE_AT, 32);
                assert_eq!(fails(case), both, "{path}");
            }
            "parameter_bit" => {
                one_bit("parameter", 16, 16);
                assert_eq!(fails(case), both, "{path}");
            }
            "other_codeword" => {
                assert_eq!(changed_parts(case), [Part::Randomizer], "{path}");
                assert_eq!(signed(case).trace().sum, 133, "{path}");
                assert_eq!(fails(case), [Root], "{path}");
            }
            "chain_value_bit" => {
                let chain: usize = change[6..8].parse().unwrap();
                one_bit(&format!("chain_{chain:02}"), VALUES_AT + 16 * chain, 16);
                assert_eq!(fails(case), [Root], "{path}");
            }
            "sibling_bit" if change == "last_sibling_zeros" => {
                assert_eq!(changed_parts(case), [Part::Sibling(32)], "{path}");
                assert_eq!(signed(case).signature.path[31], [0; N]);
                assert_eq!(fails(case), [Root], "{path}");
            }
            "sibling_bit" => {
                let level: usize = change[8..10].parse().unwrap();
                one_bit(
                    &format!("sibling_{level:02}"),
                    PATH_AT + 16 * (level - 1),
                    16,
                );
                assert_eq!(fails(case), [Root], "{path}");
            }
            "other_key" => {
                assert_eq!(changed_parts(case), [Part::Root, Part::Param], "{path}");
                assert_eq!(fails(case), both, "{path}");
            }
            "other_message" => {
                assert_eq!(changed_parts(case), [Part::Message], "{path}");
                assert_eq!(fails(case), both, "{path}");
            }
            family => panic!("{family}"),
        }
        assert_eq!(case.kind, base.kind);
    }
    // The key of another seed and the key of the same seed over another range are two keys.
    for (base, _) in BASES {
        let key = |name: &str| &case(&format!("verify/tampered/{name}_{base}")).input.key;
        assert_ne!(key("other_seed"), key("other_range"));
    }
}

/// Each case of `transplant` and of the pairs of `full_key` has a part of the signature moved:
/// a chain value along its chain, two values or two siblings swapped, or a part of the other
/// signature of the pair.
#[test]
fn the_cases_of_transplant() {
    let bases = BASES.map(|(name, _)| name);
    let from_starts = bases.map(|base| format!("from_starts_{base}"));
    let from_starts = from_starts.each_ref().map(String::as_str);
    let numbers = |text: &str| -> Vec<usize> {
        text.split('_')
            .filter_map(|word| word.parse().ok())
            .collect()
    };
    let moved = |case: &Case| {
        let (old, new) = (signed(base(case)), signed(case));
        let digits = old.trace().digits;
        (old, new, digits)
    };
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.family == "walked_chain")
    {
        let path = &case.path;
        let (old, new, digits) = moved(case);
        let [Part::Value(chain)] = changed_parts(case)[..] else {
            panic!("{path} changes more than one chain value");
        };
        let digit = usize::from(digits[chain]);
        // The chain is the first one of the signature at that digit.
        assert_eq!(
            digits.iter().position(|d| usize::from(*d) == digit),
            Some(chain),
            "{path}"
        );
        let walk = |from: usize, to: usize, value| {
            leanvm::chain(&old.param(), old.leaf(), chain, from, to, value)
        };
        let (old_value, new_value) = (old.signature.values[chain], new.signature.values[chain]);
        let change = match name(case).starts_with("step_before") {
            true => change_of(case, &from_starts).0,
            false => change_of(case, &bases).0,
        };
        let named = numbers(change)[0];
        assert_eq!(digit, named, "{path}");
        match change.rsplit_once("_digit_").unwrap().0 {
            "next_step" => assert_eq!(new_value, walk(digit, digit + 1, old_value), "{path}"),
            "end" => {
                assert!(digit < 2, "{path}");
                assert_eq!(new_value, walk(digit, 3, old_value), "{path}");
            }
            "step_before" => assert_eq!(walk(digit - 1, digit, new_value), old_value, "{path}"),
            other => panic!("{other}"),
        }
        assert_eq!(fails(case), [Root], "{path}");
    }

    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.suite == "transplant")
    {
        let path = &case.path;
        let (old, new, _) = moved(case);
        match case.family.as_str() {
            "swapped_chain_values" => {
                let [a, b] = numbers(change_of(case, &bases).0)[..] else {
                    panic!("{path}")
                };
                assert_eq!(
                    changed_parts(case),
                    [Part::Value(a), Part::Value(b)],
                    "{path}"
                );
                assert_eq!(new.signature.values[a], old.signature.values[b]);
                assert_eq!(new.signature.values[b], old.signature.values[a]);
                assert_eq!(fails(case), [Root], "{path}");
            }
            "swapped_siblings" => {
                let [a, b] = numbers(change_of(case, &bases).0)[..] else {
                    panic!("{path}")
                };
                assert_eq!(
                    changed_parts(case),
                    [Part::Sibling(a), Part::Sibling(b)],
                    "{path}"
                );
                assert_eq!(new.signature.path[a - 1], old.signature.path[b - 1]);
                assert_eq!(new.signature.path[b - 1], old.signature.path[a - 1]);
                assert_eq!(fails(case), [Root], "{path}");
            }
            "walked_chain" | "two_signatures" => {}
            family => panic!("{family}"),
        }
    }

    // The pairs: two signatures of one key at leaves next to each other.
    let pairs = [
        ("transplant", valid("range_00"), valid("range_01")),
        ("transplant", valid("top_split_0"), valid("top_split_1")),
        (
            "full_key",
            case(LEANVMS),
            case("verify/full_key/leaf_a5c37e18"),
        ),
    ];
    let mut count = 0;
    for (suite, a, b) in pairs {
        assert_eq!(a.input.key, b.input.key);
        assert_eq!(signed(a).leaf().abs_diff(signed(b).leaf()), 1);
        for (into, from) in [(a, b), (b, a)] {
            let (kept, other) = (signed(into), signed(from));
            let siblings_that_differ: Vec<Part> = (1..=HEIGHT)
                .filter(|l| kept.signature.path[l - 1] != other.signature.path[l - 1])
                .map(Part::Sibling)
                .collect();
            for part in ["path", "chain_values", "randomizer", "index"] {
                let path = format!("verify/{suite}/{part}_of_{}_in_{}", name(from), name(into));
                let case = self::case(&path);
                count += 1;
                assert_eq!(
                    (&case.family, base(case).path.as_str()),
                    (&"two_signatures".to_string(), into.path.as_str())
                );
                let new = signed(case);
                let (parts, expected) = (changed_parts(case), fails(case));
                match part {
                    "path" => {
                        assert_eq!(new.signature.path, other.signature.path, "{path}");
                        assert_eq!(parts, siblings_that_differ, "{path}");
                        assert_eq!(expected, [Root], "{path}");
                    }
                    "chain_values" => {
                        assert_eq!(new.signature.values, other.signature.values, "{path}");
                        assert_eq!(
                            parts,
                            (0..64).map(Part::Value).collect::<Vec<_>>(),
                            "{path}"
                        );
                        assert_eq!(expected, [Root], "{path}");
                    }
                    "randomizer" => {
                        assert_eq!(new.signature.randomizer, other.signature.randomizer);
                        assert_eq!(parts, [Part::Randomizer], "{path}");
                        assert_eq!(expected, [Codeword, Root], "{path}");
                    }
                    _ => {
                        assert_eq!(new.leaf(), other.leaf(), "{path}");
                        assert_eq!(parts, [Part::Index], "{path}");
                        assert_eq!(expected, [Codeword, Root], "{path}");
                    }
                }
            }
        }
    }
    assert_eq!(count, 24);
    // Two leaves under one parent differ in their first sibling only, and the two sides of the
    // middle of the tree in all of them.
    let differ = |a: &Case, b: &Case| {
        let (a, b) = (signed(a), signed(b));
        (0..HEIGHT)
            .filter(|&l| a.signature.path[l] != b.signature.path[l])
            .count()
    };
    assert_eq!(differ(pairs[0].1, pairs[0].2), 1);
    assert_eq!(differ(pairs[1].1, pairs[1].2), 32);
    assert_eq!(differ(pairs[2].1, pairs[2].2), 1);
}

/// Each case of `root` is its base under a key with another root: zeros, a changed bit, a
/// folded change, a value on the way, or the root of a path hashed in another order.
#[test]
fn the_cases_of_root() {
    let bases = BASES.map(|(name, _)| name);
    let root_of = |case: &Case| -> Digest { case.input.key[..N].try_into().unwrap() };
    for case in shared().cases().iter().filter(|case| case.suite == "root") {
        let path = &case.path;
        let family = case.family.as_str();
        if family == "zero_root_early_exit" {
            continue;
        }
        if family == "swapped_halves_of_key" {
            let (_, base) = change_of(case, &bases);
            let key = [&base.input.key[N..], &base.input.key[..N]].concat();
            assert_eq!(case.input.key, key, "{path}");
            assert_eq!(case.input.signature, base.input.signature, "{path}");
            assert_eq!(fails(case), [Codeword, Root], "{path}");
            continue;
        }
        // Every other family changes the root and nothing else, and fails the root alone.
        assert_eq!(changed_parts(case), [Part::Root], "{path}");
        assert_eq!(fails(case), [Root], "{path}");
        let (old, root) = (signed(base(case)), root_of(case));
        let trace = old.trace();
        assert_eq!(trace.reached(), leanvm::root_of(&old.key), "{path}");
        let bits = changed_bits(case);
        match family {
            "zero_root" => {
                change_of(case, &bases);
                assert_eq!(root, [0; N], "{path}");
            }
            "zero_key" => {
                assert_eq!(base(case).path, valid("parameter_zeros").path);
                assert_eq!(case.input.key, [0; 32], "{path}");
            }
            "changed_bit" => {
                let (change, _) = change_of(case, &bases);
                let expected = match change {
                    "root_first_bit" => (0, 0x80),
                    "root_last_bit" => (15, 0x01),
                    change => {
                        let byte: usize =
                            change.strip_prefix("root_byte_").unwrap().parse().unwrap();
                        (byte, 1 << (byte % 8))
                    }
                };
                assert_eq!(bits, [expected], "{path}");
            }
            "folded_halves" => {
                let (change, _) = change_of(case, &bases[..1]);
                let difference: Vec<u8> = (0..N).map(|i| root[i] ^ trace.reached()[i]).collect();
                let unit = match change.rsplit_once("_in_").unwrap().1 {
                    "both_halves" => 8,
                    "four_quarters" => 4,
                    "every_byte" => 1,
                    other => panic!("{other}"),
                };
                // The same change in each unit, which isn't the same change in a smaller one.
                assert!(
                    difference
                        .chunks(unit)
                        .all(|chunk| chunk == &difference[..unit]),
                    "{path}"
                );
                let first = &difference[..unit];
                assert!(
                    unit == 1 || first[..unit / 2] != first[unit / 2..],
                    "{path}"
                );
                let ones: u32 = first.iter().map(|byte| byte.count_ones()).sum();
                match change.starts_with("same_bit_") {
                    true => assert_eq!(ones, 1, "{path}"),
                    false => assert!(first.iter().all(|byte| *byte != 0), "{path}"),
                }
            }
            "swapped_children" => {
                let (change, _) = change_of(case, &PATH_BASES);
                let level: usize = change
                    .strip_prefix("swapped_children_")
                    .unwrap()
                    .parse()
                    .unwrap();
                assert_eq!(folded(&old, None), trace.reached(), "{path}");
                assert_eq!(root, folded(&old, Some(level)), "{path}");
            }
            "value_on_the_way" => {
                let (change, _) = change_of(case, &PATH_BASES);
                let value = match change {
                    "leaf_hash" => trace.leaf,
                    "last_sibling" => old.signature.path[31],
                    change => {
                        let level: usize = change.strip_prefix("node_").unwrap().parse().unwrap();
                        assert!((1..=31).contains(&level), "{path}");
                        trace.nodes[level - 1]
                    }
                };
                assert_eq!(root, value, "{path}");
            }
            "refilled" => {
                // The signature with new siblings, under the key that signed it.
                let refilled = base(case);
                assert_eq!(case.input.key, base(refilled).input.key, "{path}");
            }
            family => panic!("{family}"),
        }
    }
    assert_eq!(signed(valid("bit_08")).leaf(), 0x0000_0100);

    // A root of zeros with an input that stops before the root is compared.
    let early = |name: &str| case(&format!("verify/root/{name}"));
    let not_codeword = early("not_codeword");
    assert_eq!(
        base(not_codeword).path,
        "verify/codeword/sum_132_leaf_00000000"
    );
    assert_eq!(changed_parts(not_codeword), [Part::Root]);
    assert_eq!(not_codeword.input.key[..N], [0; N]);
    assert_eq!(fails(not_codeword), [Codeword, Root]);

    let leaf_0 = valid("leaf_00000000");
    let zero_root = [&[0; N][..], &leaf_0.input.key[N..]].concat();
    let signature = &leaf_0.input.signature;
    for (name, expected) in [
        ("signature_0000_bytes", vec![]),
        ("signature_1555_bytes", signature[..1555].to_vec()),
        ("signature_1557_bytes", [&signature[..], &[0]].concat()),
    ] {
        let case = early(name);
        assert_eq!(base(case).path, leaf_0.path);
        assert_eq!(
            (&case.input.key, &case.input.message),
            (&zero_root, &leaf_0.input.message)
        );
        assert_eq!(case.input.signature, expected, "{name}");
        assert_eq!(fails(case), [Size], "{name}");
    }
    let old = fixtures::two_layer();
    let case = early("signature_2404_bytes");
    assert_eq!(
        case.input.key,
        [&[0; N][..], &old.xmss_pubkey[N..]].concat()
    );
    assert_eq!(
        (&case.input.message[..], &case.input.signature),
        (&old.message[..], &old.signature)
    );
    assert_eq!(fails(case), [Size]);
}

/// Each case of `length` has a field of the size that its name says, and the bytes of its base
/// otherwise. The two cases of `degenerate` are one byte repeated.
#[test]
fn the_cases_of_length_and_degenerate() {
    let get = |name: &str| case(&format!("verify/length/{name}"));
    let zero_end = valid("last_sibling_zeros");
    assert_eq!(zero_end.input.signature[1540..], [0; 16]);
    for (name, size) in [("without_last_byte", 1555), ("without_last_sibling", 1540)] {
        let case = get(name);
        assert_eq!(base(case).path, zero_end.path);
        assert_eq!(
            (&case.input.key, &case.input.message),
            (&zero_end.input.key, &zero_end.input.message)
        );
        assert_eq!(
            case.input.signature,
            zero_end.input.signature[..size],
            "{name}"
        );
        assert_eq!(fails(case), [Size], "{name}");
    }

    let leaf_0 = valid("leaf_00000000");
    let (key, message, signature) = (
        &leaf_0.input.key,
        &leaf_0.input.message,
        &leaf_0.input.signature,
    );
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.family == "longer")
    {
        assert_eq!(base(case).path, leaf_0.path);
        assert_eq!((&case.input.key, &case.input.message), (key, message));
        let (kept, added) = case.input.signature.split_at(SIGNATURE_SIZE);
        assert_eq!(kept, signature);
        match name(case).strip_prefix("more_") {
            Some(more) => {
                let (size, fill) = more.split_once('_').unwrap();
                let byte = if fill == "zeros" { 0x00 } else { 0xff };
                assert_eq!(added, vec![byte; size.parse().unwrap()], "{}", case.path);
            }
            None => assert_eq!(added, signature),
        }
        assert_eq!(fails(case), [Size], "{}", case.path);
    }
    for (name, sizes) in [
        ("key_31_bytes", (31, 32, 1556)),
        ("key_33_bytes", (33, 32, 1556)),
        ("message_31_bytes", (32, 31, 1556)),
        ("message_33_bytes", (32, 33, 1556)),
        ("empty_signature", (32, 32, 0)),
    ] {
        let case = get(name);
        assert_eq!(base(case).path, leaf_0.path);
        let input = &case.input;
        assert_eq!(
            (input.key.len(), input.message.len(), input.signature.len()),
            sizes
        );
        // Each field is the one of the base, cut or with a zero byte after it.
        for (field, whole) in [
            (&input.key, key),
            (&input.message, message),
            (&input.signature, signature),
        ] {
            let shared = field.len().min(whole.len());
            assert_eq!(field[..shared], whole[..shared], "{name}");
            assert!(field[shared..].iter().all(|byte| *byte == 0), "{name}");
        }
        assert_eq!(fails(case), [Size], "{name}");
    }

    let old = fixtures::two_layer();
    let uncut = get("two_layer");
    assert_eq!(
        uncut.input,
        Input::new(&old.xmss_pubkey, &old.message, &old.signature)
    );
    assert_eq!(fails(uncut), [Size]);
    let cut = get("two_layer_first_1556");
    assert_eq!(
        cut.input,
        Input::new(&old.xmss_pubkey, &old.message, &old.signature[..1556])
    );
    assert_eq!(fails(cut), [Codeword, Root]);

    // The digits of the two digests sum to 105 and to 88, so both stop at the codeword check.
    for (name, byte, sum) in [("zeros", 0x00, 105), ("ones", 0xff, 88)] {
        let case = case(&format!("verify/degenerate/{name}"));
        assert_eq!(whole(&case.input), vec![byte; END], "{name}");
        assert_eq!(fails(case), [Codeword, Root], "{name}");
        assert_eq!(signed(case).trace().sum, sum, "{name}");
    }
}

/// The signature under leanVM's test key is at the leaf next to leanVM's, with the path that
/// follows from leanVM's: the leaf of leanVM's signature first, and then its siblings.
#[test]
fn the_signature_under_leanvms_key() {
    let (known, next) = (signed(case(LEANVMS)), case("verify/full_key/leaf_a5c37e18"));
    assert_eq!(next.kind, Kind::Full);
    let next = signed(next);
    assert_eq!((known.leaf(), next.leaf()), (0xa5c3_7e19, 0xa5c3_7e18));
    assert_eq!(next.key, known.key);
    assert_ne!(next.message, known.message);
    assert_eq!(next.signature.path[0], known.trace().leaf);
    assert_eq!(known.signature.path[0], next.trace().leaf);
    assert_eq!(next.signature.path[1..], known.signature.path[1..]);
    // The two meet at the first node, which is a node of leanVM's tree.
    assert_eq!(next.trace().nodes, known.trace().nodes);
}

/// The `format.md` of each suite names every family of the suite, and no suite is without one.
#[test]
fn each_format_names_its_families() {
    let ours: Vec<&str> = FAMILIES[1..].iter().map(|(suite, _)| *suite).collect();
    assert_eq!(super::FORMATS.map(|(suite, _)| suite).to_vec(), ours);
    for (suite, families) in &FAMILIES[1..] {
        let path = format!("verify/{suite}/format.md");
        let text = String::from_utf8(shared().file(&path).unwrap().to_vec()).unwrap();
        for family in *families {
            assert!(
                text.contains(&format!("`{family}`")),
                "{path} doesn't name {family}"
            );
        }
        assert!(
            text.ends_with('\n') && !text.contains("placeholder"),
            "{path}"
        );
    }
}

/// A case with a base is a change of a case that verifies, or of a case of `codeword`.
#[test]
fn a_base_is_a_case_that_verifies() {
    for case in shared().cases() {
        let Some(base) = &case.base else { continue };
        let base = self::case(base);
        let verifies = fails(base).is_empty();
        assert!(
            verifies || case.path == "verify/root/not_codeword",
            "{}",
            case.path
        );
        assert_ne!(case.input, base.input, "{} is its base", case.path);
    }
}
