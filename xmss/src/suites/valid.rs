//! The `valid` suite: signatures that verify.
//!
//! Most of them are signed by leanVM under a key of their own, pruned to their leaf. The
//! families choose the leaves: one bit of the index, all but one, runs of ones from each end,
//! patterns across the bytes, and drawn ones. Two families share a key over a range, for the
//! cases that move parts between two signatures of one key. The built ones have no secret key:
//! they have the bytes that a signer doesn't give, such as a field of zeros.

use std::array;
use std::collections::{BTreeMap, BTreeSet};
use std::thread;

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled;
use crate::case::{Case, Kind, Meant, Vectors};
use crate::leanvm::{
    self, CHAINS, Digest, HEIGHT, LAST_POSITION, LeafIndex, Message, N, PublicParam, Randomizer,
    SecretKey, Signature,
};
use crate::suites::{Base, Signed};
use crate::threads::parallel;

pub const SUITE: &str = "valid";

/// The leaves of the signatures that most families of the other suites change. Every node of
/// the path is a left child at the first and a right child at the second, and the third has
/// both in each byte of its index. It is the leaf of leanVM's test signature.
pub const BASE_LEAVES: [LeafIndex; 3] = [0, 0xffff_ffff, 0xa5c3_7e19];

/// The leaves of the `named` family: the three above, patterns across the bytes of the index,
/// two bits on each side of a byte, and the first and the last bit.
const NAMED: [LeafIndex; 16] = [
    0,
    0xffff_ffff,
    0xa5c3_7e19,
    0x5555_5555,
    0xaaaa_aaaa,
    0x5a5a_5a5a,
    0xa5a5_a5a5,
    0x00ff_00ff,
    0xff00_ff00,
    0x0102_0304,
    0x1234_5678,
    0xdead_beef,
    0x0000_0180,
    0x0001_8000,
    0x0180_0000,
    0x8000_0001,
];

/// How many leaves the `drawn` family has.
const DRAWN: usize = 32;

/// The last leaf of the key of the `range` family, which is over the leaves from 0 to this one.
const RANGE_LAST: LeafIndex = 0xffff;

/// How many signatures the `range` family has.
const RANGE: usize = 16;

/// The two leaves of the `top_split` family: the last one under the left child of the root and
/// the first one under the right child.
const TOP_SPLIT: [LeafIndex; 2] = [0x7fff_ffff, 0x8000_0000];

/// The name of the case at a leaf, in the families that name a case after its leaf.
pub fn leaf_name(leaf: LeafIndex) -> String {
    format!("leaf_{leaf:08x}")
}

/// The cases of the suite, by their name.
pub struct Valid {
    cases: BTreeMap<String, Base>,
    /// The one-time key of each case that was built from chain starts.
    one_time: BTreeMap<String, OneTimeKey>,
}

impl Valid {
    pub fn get(&self, name: &str) -> &Base {
        self.cases
            .get(name)
            .unwrap_or_else(|| panic!("no valid case {name}"))
    }

    /// The cases at the three leaves of `BASE_LEAVES`, under keys pruned to them.
    pub fn bases(&self) -> [&Base; 3] {
        BASE_LEAVES.map(|leaf| self.get(&leaf_name(leaf)))
    }

    /// The one-time key of a case of the `from_starts` family.
    pub fn one_time(&self, name: &str) -> &OneTimeKey {
        &self.one_time[name]
    }
}

/// Which of the 256 arms were taken: each of the 64 chains at each of the 4 digits. A verifier
/// with unrolled chains has code for each one.
#[derive(Clone, PartialEq, Eq)]
pub struct Arms([[bool; LAST_POSITION + 1]; CHAINS]);

impl Default for Arms {
    fn default() -> Self {
        Self([[false; LAST_POSITION + 1]; CHAINS])
    }
}

impl Arms {
    /// Marks the arms of a digest, and returns how many of them are new.
    pub fn take(&mut self, digits: &[u8; CHAINS]) -> usize {
        let mut new = 0;
        for (taken, &digit) in self.0.iter_mut().zip(digits) {
            new += usize::from(!taken[usize::from(digit)]);
            taken[usize::from(digit)] = true;
        }
        new
    }

    pub fn all(&self) -> bool {
        self.0.iter().all(|chain| chain.iter().all(|&taken| taken))
    }
}

/// The signature at `leaf` of a key pruned to it, by leanVM. `name` gives the seed of the key
/// and the message.
fn pruned(name: &str, leaf: LeafIndex) -> Signed {
    let secret = SecretKey::over(&labeled(&format!("valid {name} key")), leaf..=leaf);
    let message = labeled(&format!("valid {name} message"));
    Signed {
        key: secret.public_key(),
        message,
        signature: secret.sign(&message, leaf),
    }
}

/// A signature from chain values, before the search that makes its digest a codeword. The
/// cases set the parts that they are about, and the rest stays as drawn.
struct Draft {
    param: PublicParam,
    leaf: LeafIndex,
    message: Message,
    randomizer: Randomizer,
    values: [Digest; CHAINS],
    path: [Digest; HEIGHT],
}

impl Draft {
    /// Every part drawn from the name of the case.
    fn drawn(name: &str, leaf: LeafIndex) -> Self {
        let label = format!("valid {name}");
        Self {
            param: build::drawn(&format!("{label} parameter")),
            leaf,
            message: labeled(&format!("{label} message")),
            randomizer: build::drawn(&format!("{label} randomizer")),
            values: build::drawn_values(&label),
            path: build::drawn_path(&label),
        }
    }

    /// The signature with the first randomizer from the draft's on that gives a codeword.
    fn search_randomizer(mut self) -> Signed {
        self.randomizer = build::search_randomizer(
            &self.param,
            self.leaf,
            &self.message,
            &self.randomizer,
            Pattern::CODEWORD,
        );
        self.signed()
    }

    /// The signature with the randomizer of the draft, and the first message from the draft's
    /// on that gives a codeword. The search changes the second half of the message.
    fn search_message(mut self) -> Signed {
        self.message = build::search_message(
            &self.param,
            self.leaf,
            &self.message,
            &self.randomizer,
            Pattern::CODEWORD,
        );
        self.signed()
    }

    /// The signature of the draft, under the key with the root that it reaches.
    fn signed(self) -> Signed {
        let signature = Signature {
            leaf: self.leaf,
            randomizer: self.randomizer,
            values: self.values,
            path: self.path,
        };
        Signed {
            key: build::key_reached(&self.param, &self.message, &signature),
            message: self.message,
            signature,
        }
    }
}

/// The signature with another path, under the key with the root that it now reaches.
fn with_path(signed: &Signed, path: [Digest; HEIGHT]) -> Signed {
    let signature = Signature {
        path,
        ..signed.signature.clone()
    };
    Signed {
        key: build::key_reached(&signed.param(), &signed.message, &signature),
        message: signed.message,
        signature,
    }
}

/// The leaves of the families with one leaf per case and a key pruned to it, with the family
/// and the name of each case. A leaf that two families have is in the first one.
fn pruned_leaves() -> Vec<(&'static str, String, LeafIndex)> {
    let mut leaves: Vec<(&'static str, String, LeafIndex)> = Vec::new();
    let bits = 0..HEIGHT as u32;
    leaves.extend(bits.clone().map(|k| ("bit", format!("bit_{k:02}"), 1 << k)));
    leaves.extend(
        bits.clone()
            .map(|k| ("all_but_bit", format!("all_but_bit_{k:02}"), !(1 << k))),
    );
    // Runs of ones from the low end and from the high end. The shortest and the longest are
    // leaves of the two families above, or of the named ones.
    let runs = 2..HEIGHT as u32 - 1;
    leaves.extend(
        runs.clone()
            .map(|k| ("low_ones", format!("low_ones_{k:02}"), (1 << k) - 1)),
    );
    leaves.extend(runs.map(|k| ("high_ones", format!("high_ones_{k:02}"), !((1 << k) - 1))));
    leaves.extend(NAMED.map(|leaf| ("named", leaf_name(leaf), leaf)));

    let mut taken: BTreeSet<LeafIndex> = leaves.iter().map(|(_, _, leaf)| *leaf).collect();
    assert_eq!(taken.len(), leaves.len(), "a leaf in two families");
    for i in 0..DRAWN {
        let leaf = (0..)
            .map(|attempt| labeled(&format!("valid drawn leaf {i} attempt {attempt}")))
            .map(|bytes| LeafIndex::from_le_bytes(bytes[..4].try_into().unwrap()))
            .find(|leaf| !taken.contains(leaf))
            .unwrap();
        taken.insert(leaf);
        leaves.push(("drawn", format!("drawn_{i:02}"), leaf));
    }
    leaves
}

/// The leaves of the `range` family, in order: the first two, drawn ones, and the last.
fn range_leaves() -> Vec<LeafIndex> {
    let mut leaves = BTreeSet::from([0, 1, RANGE_LAST]);
    let mut attempt = 0;
    while leaves.len() < RANGE {
        let bytes = labeled(&format!("valid range leaf attempt {attempt}"));
        leaves.insert(LeafIndex::from_le_bytes(bytes[..4].try_into().unwrap()) & RANGE_LAST);
        attempt += 1;
    }
    leaves.into_iter().collect()
}

/// Adds the suite.
pub fn add(vectors: &mut Vectors) -> Valid {
    let mut valid = Valid {
        cases: BTreeMap::new(),
        one_time: BTreeMap::new(),
    };
    fn add(
        vectors: &mut Vectors,
        valid: &mut Valid,
        family: &str,
        name: &str,
        kind: Kind,
        signed: Signed,
    ) {
        let case = Case::new(SUITE, family, name, kind, Meant::Verifies, signed.input());
        vectors.add(case.clone());
        assert!(
            valid
                .cases
                .insert(name.to_string(), Base::of(case))
                .is_none()
        );
    }

    // The key over a range is the one piece of a run that takes seconds on one thread, so it
    // is built while the other cases are signed.
    let range_key = thread::spawn(|| SecretKey::over(&labeled("valid range key"), 0..=RANGE_LAST));

    // A leaf per case, each under a key pruned to it.
    let leaves = pruned_leaves();
    let signed = parallel(&leaves, |(_, name, leaf)| pruned(name, *leaf));
    for ((family, name, _), signed) in leaves.iter().zip(signed) {
        add(vectors, &mut valid, family, name, Kind::Pruned, signed);
    }

    // Leaf 0, where a proof of possession is, until each of the 64 chains was at each of the 4
    // digits there. A candidate that takes no new arm isn't kept.
    let mut taken = Arms::default();
    taken.take(&valid.get(&leaf_name(0)).signed.trace().digits);
    let (mut kept, mut candidate) = (0, 0);
    while !taken.all() {
        let candidates: Vec<usize> = (candidate..candidate + 16).collect();
        candidate += candidates.len();
        let signed = parallel(&candidates, |candidate| {
            pruned(&format!("arms_leaf0 candidate {candidate}"), 0)
        });
        for signed in signed {
            if taken.take(&signed.trace().digits) > 0 {
                let name = format!("arms_leaf0_{kept:02}");
                add(
                    vectors,
                    &mut valid,
                    "arms_leaf0",
                    &name,
                    Kind::Pruned,
                    signed,
                );
                kept += 1;
            }
        }
    }

    // One key over the first 2^16 leaves. The 16 lowest siblings of its signatures are real
    // nodes, and its first two leaves are next to each other.
    let secret = range_key.join().unwrap();
    let leaves: Vec<(usize, LeafIndex)> = range_leaves().into_iter().enumerate().collect();
    let signed = parallel(&leaves, |(i, leaf)| {
        let message = labeled(&format!("valid range_{i:02} message"));
        Signed {
            key: secret.public_key(),
            message,
            signature: secret.sign(&message, *leaf),
        }
    });
    for ((i, _), signed) in leaves.iter().zip(signed) {
        let name = format!("range_{i:02}");
        add(vectors, &mut valid, "range", &name, Kind::Range, signed);
    }

    // One key over the two leaves on each side of the middle of the tree. Their paths have no
    // sibling in common.
    let secret = SecretKey::over(&labeled("valid top_split key"), TOP_SPLIT[0]..=TOP_SPLIT[1]);
    for (i, leaf) in TOP_SPLIT.into_iter().enumerate() {
        let name = format!("top_split_{i}");
        let message = labeled(&format!("valid {name} message"));
        let signed = Signed {
            key: secret.public_key(),
            message,
            signature: secret.sign(&message, leaf),
        };
        add(vectors, &mut valid, "top_split", &name, Kind::Range, signed);
    }

    // Built, with bytes that a signer doesn't give. The cases of zeros are at leaf 0, whose
    // index is zeros too, and the ones of `0xff` at the last leaf.
    let (zeros, ones): (Digest, Digest) = ([0x00; N], [0xff; N]);
    let (first, last, mixed) = (BASE_LEAVES[0], BASE_LEAVES[1], BASE_LEAVES[2]);
    let unusual: Vec<(&str, Signed)> = vec![
        ("randomizer_zeros", {
            let mut draft = Draft::drawn("randomizer_zeros", first);
            draft.randomizer = zeros;
            draft.search_message()
        }),
        ("randomizer_ones", {
            let mut draft = Draft::drawn("randomizer_ones", last);
            draft.randomizer = ones;
            draft.search_message()
        }),
        ("message_zeros", {
            let mut draft = Draft::drawn("message_zeros", first);
            draft.message = [0x00; 32];
            draft.search_randomizer()
        }),
        ("message_ones", {
            let mut draft = Draft::drawn("message_ones", last);
            draft.message = [0xff; 32];
            draft.search_randomizer()
        }),
        ("chain_values_zeros", {
            let mut draft = Draft::drawn("chain_values_zeros", first);
            draft.values = [zeros; CHAINS];
            draft.search_randomizer()
        }),
        ("siblings_zeros", {
            let mut draft = Draft::drawn("siblings_zeros", first);
            draft.path = [zeros; HEIGHT];
            draft.search_randomizer()
        }),
        ("last_sibling_zeros", {
            let mut draft = Draft::drawn("last_sibling_zeros", first);
            draft.path[HEIGHT - 1] = zeros;
            draft.search_randomizer()
        }),
        ("siblings_equal_to_nodes", {
            // Each sibling is the node that it is hashed with, from the leaf up.
            let signed = Draft::drawn("siblings_equal_to_nodes", mixed).search_randomizer();
            let (param, leaf) = (signed.param(), signed.leaf());
            let mut node = signed.trace().leaf;
            let path = array::from_fn(|level| {
                let sibling = node;
                let index = (u64::from(leaf) >> (level + 1)) as u32;
                node = leanvm::node(&param, level + 1, index, &[sibling, sibling]);
                sibling
            });
            with_path(&signed, path)
        }),
        ("parameter_zeros", {
            let mut draft = Draft::drawn("parameter_zeros", first);
            draft.param = zeros;
            draft.search_randomizer()
        }),
        ("parameter_ones", {
            let mut draft = Draft::drawn("parameter_ones", last);
            draft.param = ones;
            draft.search_randomizer()
        }),
        ("all_ones", {
            // Every field but the message, and the root that follows from the rest. With the
            // message at `0xff` too the digest is fixed, and it isn't a codeword.
            let mut draft = Draft::drawn("all_ones", last);
            draft.param = ones;
            draft.randomizer = ones;
            draft.values = [ones; CHAINS];
            draft.path = [ones; HEIGHT];
            draft.search_message()
        }),
    ];
    for (name, signed) in unusual {
        add(
            vectors,
            &mut valid,
            "unusual_bytes",
            name,
            Kind::Built,
            signed,
        );
    }

    // A root with a zero byte at one end. The root is a hash, so the last sibling is drawn
    // again until it has one, about 256 times.
    for (name, zero, other) in [
        ("root_first_byte_zero", 0, N - 1),
        ("root_last_byte_zero", N - 1, 0),
    ] {
        let signed = Draft::drawn(name, first).search_randomizer();
        let signed = (0..)
            .map(|attempt| {
                let mut path = signed.signature.path;
                path[HEIGHT - 1] = build::drawn(&format!("valid {name} last sibling {attempt}"));
                with_path(&signed, path)
            })
            .find(|signed| signed.key[zero] == 0 && signed.key[other] != 0)
            .unwrap();
        add(
            vectors,
            &mut valid,
            "zero_in_root",
            name,
            Kind::Built,
            signed,
        );
    }

    // A digest with a byte of `0x40`: the last of its four digits is 1 and the other three are
    // 0. A verifier that reads the digits of a byte with masks can go wrong on one value of the
    // byte and on no other, and this is the value that no signed case has. Such a codeword is
    // one digest in 69 million.
    let name = "digest_byte_40";
    let mut draft = Draft::drawn(name, first);
    draft.randomizer = build::search_randomizer(
        &draft.param,
        draft.leaf,
        &draft.message,
        &draft.randomizer,
        Pattern::CODEWORD.with_byte(0x40),
    );
    let signed = draft.signed();
    assert!(signed.trace().digest.contains(&0x40));
    add(
        vectors,
        &mut valid,
        "digest_byte",
        name,
        Kind::Built,
        signed,
    );

    // From chain starts, as a signer builds a one-time key. The cases that put a chain value
    // back by a step need the values below the ones of the signature.
    for leaf in BASE_LEAVES {
        let name = format!("from_starts_{}", leaf_name(leaf));
        let label = format!("valid {name}");
        let param = build::drawn(&format!("{label} parameter"));
        let one_time = OneTimeKey::drawn(&label, &param, leaf);
        let path = build::drawn_path(&label);
        let message = labeled(&format!("{label} message"));
        let first = build::drawn(&format!("{label} randomizer"));
        let randomizer =
            build::search_randomizer(&param, leaf, &message, &first, Pattern::CODEWORD);
        let signed = Signed {
            key: one_time.key(&path),
            message,
            signature: one_time.sign(&message, &randomizer, &path),
        };
        add(
            vectors,
            &mut valid,
            "from_starts",
            &name,
            Kind::Built,
            signed,
        );
        valid.one_time.insert(name, one_time);
    }

    // The siblings of a signed signature drawn again, under the root that they now reach. The
    // `root` suite has the same signature under the root of its key, which rejects it.
    for base in valid.bases().map(Base::clone) {
        let name = format!("siblings_filled_again_{}", base.name());
        let signed = with_path(&base.signed, build::drawn_path(&format!("valid {name}")));
        let input = signed.input();
        let case = Case::new(
            SUITE,
            "refilled",
            &name,
            Kind::Built,
            Meant::Verifies,
            input,
        );
        let case = case.based_on(&base.case);
        vectors.add(case.clone());
        assert!(valid.cases.insert(name, Base::of(case)).is_none());
    }

    // Every arm is also taken at the other leaves.
    let mut elsewhere = Arms::default();
    for base in valid.cases.values().filter(|base| base.signed.leaf() != 0) {
        elsewhere.take(&base.signed.trace().digits);
    }
    assert!(
        elsewhere.all(),
        "an arm isn't taken at the leaves other than 0"
    );
    valid
}
