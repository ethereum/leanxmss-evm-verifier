//! The `codeword` suite: signatures whose digest isn't a codeword, and that pass every other
//! check.
//!
//! Each one is built from `OneTimeKey` chain starts, with a randomizer that gives a digest of
//! a chosen sum under `pk.root = one_time.root(&path)`. Walking every chain from its digit to
//! position 3 reaches `pk.root`, so the codeword check is the only one that rejects it.

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled_message;
use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::leanvm::{self, LeafIndex};
use crate::suites::valid::{BASE_LEAVES, leaf_name};

pub const SUITE: &str = "codeword";

/// The digit sums of each family, which aren't 147 (`0x93`, max 216). The sums next to 147 are
/// at the three base leaves. The others are at the first and the last of them, since rare sums
/// take millions of randomizers.
const SUMS: [(&str, &[usize], &[LeafIndex]); 5] = [
    // `>=` or `<=` in place of `==`, or a target off by one. 146 also flips bit 0.
    ("off_by_one", &[146, 148], &BASE_LEAVES),
    // 147 with bit 1, 2, 3 or 4 changed. 131 is also 147 modulo 16.
    ("bit_of_sum", &[145, 151, 155, 131], &OTHER_LEAVES),
    // 147 modulo 64 and 32 (modulo 16 is 131, already in `bit_of_sum`).
    ("low_bits_of_sum", &[83, 115], &OTHER_LEAVES),
    // The chain steps of a codeword, 3 * 72 - 147, in place of its digits.
    ("steps", &[69], &OTHER_LEAVES),
    // 147 is 0x93.
    ("wrong_constant", &[93], &OTHER_LEAVES),
];

/// The leaves of the sums that aren't next to 147.
const OTHER_LEAVES: [LeafIndex; 2] = [BASE_LEAVES[0], BASE_LEAVES[2]];

/// A signature at `leaf` whose digest fits `pattern` and whose chains and path reach `pk.root`.
fn built(name: &str, leaf: LeafIndex, pattern: Pattern) -> Input {
    let label = format!("codeword {name}");
    let param = build::drawn(&format!("{label} parameter"));
    let one_time = OneTimeKey::drawn(&label, &param, leaf);
    let path = build::drawn_path(&label);
    let root = one_time.root(&path);
    let key = leanvm::key_of(&root, &param);
    let message = labeled_message(&format!("{label} message"));
    let first = build::drawn(&format!("{label} randomizer"));
    let randomizer = build::search_randomizer(&param, &root, leaf, &message, &first, pattern);
    let signature = one_time.sign_for(&root, &message, &randomizer, &path);
    Input::new(&key, &message, &signature.to_bytes())
}

pub fn add(vectors: &mut Vectors) {
    let meant = || Meant::Fails(vec![Check::Codeword]);
    for (family, sums, leaves) in SUMS {
        for &sum in sums {
            for &leaf in leaves {
                let name = format!("sum_{sum:03}_{}", leaf_name(leaf));
                let input = built(&name, leaf, Pattern::sum(sum));
                vectors.add(Case::new(SUITE, family, &name, Kind::Built, meant(), input));
            }
        }
    }
}
