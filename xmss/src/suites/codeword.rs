//! The `codeword` suite: signatures whose digest isn't a codeword, and that pass every other
//! check.
//!
//! Each one is built from chain values, with a randomizer that gives a digest of a chosen sum,
//! under the key with the root that its chains reach. So the check of the sum is the only one
//! that rejects it, and a verifier with a wrong check accepts one of them.

use crate::build::{self, Pattern};
use crate::bytes::labeled;
use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::leanvm::{CHAINS, LeafIndex, Signature};
use crate::suites::valid::{BASE_LEAVES, leaf_name};

pub const SUITE: &str = "codeword";

/// The digit sum of a codeword of the two-layer scheme, over its first 58 digits. The last 6
/// were zero.
const OLD_TARGET_SUM: usize = 106;
/// The family of the cases about the two-layer scheme.
const OLD_TARGET: &str = "old_target";
/// The digits of the two-layer scheme that weren't zero.
const OLD_CHAINS: usize = 58;

/// The digit sums of each family, which aren't 133. The sums next to 133 are at the three base
/// leaves. The others are at the first and at the last of them, since some take millions of
/// randomizers.
const SUMS: [(&str, &[usize], &[LeafIndex]); 6] = [
    // `>=` or `<=` in place of `==`, or a target off by one.
    ("off_by_one", &[132, 134], &BASE_LEAVES),
    // 133 with bit 1, bit 2 or bit 3 changed. Bit 0 is 132.
    ("bit_of_sum", &[135, 129, 141], &OTHER_LEAVES),
    // 133 modulo 64, 32 and 16.
    ("low_bits_of_sum", &[69, 101, 117], &OTHER_LEAVES),
    // The target of the two-layer scheme.
    (OLD_TARGET, &[OLD_TARGET_SUM], &OTHER_LEAVES),
    // The chain steps of a codeword, 3 * 64 - 133, in place of its digits.
    ("steps", &[59], &OTHER_LEAVES),
    // 133 is 0x85.
    ("wrong_constant", &[85], &OTHER_LEAVES),
];

/// The leaves of the sums that aren't next to 133.
const OTHER_LEAVES: [LeafIndex; 2] = [BASE_LEAVES[0], BASE_LEAVES[2]];

/// A signature at `leaf` whose digest fits `pattern`, under the key that it reaches.
fn built(name: &str, leaf: LeafIndex, pattern: Pattern) -> Input {
    let label = format!("codeword {name}");
    let param = build::drawn(&format!("{label} parameter"));
    let message = labeled(&format!("{label} message"));
    let first = build::drawn(&format!("{label} randomizer"));
    let signature = Signature {
        leaf,
        randomizer: build::search_randomizer(&param, leaf, &message, &first, pattern),
        values: build::drawn_values(&label),
        path: build::drawn_path(&label),
    };
    let key = build::key_reached(&param, &message, &signature);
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
        if family != OLD_TARGET {
            continue;
        }
        // A codeword of the two-layer scheme: the last 6 digits are zero and the others sum to
        // 106.
        let last_digits = !0 << (2 * OLD_CHAINS);
        let old = Pattern::sum(OLD_TARGET_SUM).with_bits(last_digits, 0);
        for leaf in OTHER_LEAVES {
            let name = format!("old_codeword_{}", leaf_name(leaf));
            let input = built(&name, leaf, old);
            vectors.add(Case::new(SUITE, family, &name, Kind::Built, meant(), input));
        }
    }
    const _: () = assert!(OLD_CHAINS < CHAINS);
}
