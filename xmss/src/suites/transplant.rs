//! The `transplant` suite: a signature that verifies, with a part moved to where it doesn't
//! belong.
//!
//! Every part is a value that some hash of the scheme gives, so these are the changes that a
//! forger would try: a chain value walked along its chain, two values or two siblings in each
//! other's place, and parts of another signature of the same key.

use crate::case::{Case, Meant, Vectors};
use crate::explain::Check;
use crate::leanvm::{self, LAST_POSITION};
use crate::suites::Base;
use crate::suites::valid::Valid;

pub const SUITE: &str = "transplant";

/// The pairs of chains whose values are swapped.
const CHAINS_SWAPPED: [(usize, usize); 3] = [(0, 1), (0, 63), (31, 32)];

/// The pairs of levels whose siblings are swapped, from 1 for the sibling of the leaf.
const LEVELS_SWAPPED: [(usize, usize); 3] = [(1, 2), (16, 17), (31, 32)];

/// The pairs of signatures of one key, at two leaves next to each other, whose parts are
/// moved from one to the other: the first two leaves of the `range` family, whose paths differ
/// in their first sibling only, and the two of `top_split`, whose paths have no sibling in
/// common.
const PAIRS: [(&str, &str); 2] = [("range_00", "range_01"), ("top_split_0", "top_split_1")];

/// The parts that are moved between two signatures.
const MOVED: [&str; 4] = ["path", "chain_values", "randomizer", "index"];

/// The cases that move a part of `b` into `a`, and a part of `a` into `b`, for two signatures
/// of one key. With the path or the chain values of the other one the digest stays, so only
/// the root rejects. The randomizer and the index of the other one change the digest.
pub fn two_signatures(suite: &str, a: &Base, b: &Base) -> Vec<Case> {
    assert_eq!(a.signed.key, b.signed.key, "two signatures of one key");
    let mut cases = Vec::new();
    for (into, from) in [(a, b), (b, a)] {
        let other = &from.signed.signature;
        for part in MOVED {
            let input = into.with_signature(|signature| match part {
                "path" => signature.path = other.path,
                "chain_values" => signature.values = other.values,
                "randomizer" => signature.randomizer = other.randomizer,
                _ => signature.leaf = other.leaf,
            });
            let meant = match part {
                "path" | "chain_values" => Meant::Fails(vec![Check::Root]),
                _ => Meant::Rejected,
            };
            let name = format!("{part}_of_{}_in_{}", from.name(), into.name());
            cases.push(into.changed(suite, "two_signatures", &name, meant, input));
        }
    }
    cases
}

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let root = || Meant::Fails(vec![Check::Root]);
    for base in valid.bases() {
        let signed = &base.signed;
        let (param, leaf) = (signed.param(), signed.leaf());
        let digits = signed.trace().digits;
        // The first chain that the signature has at a digit.
        let chain_at = |digit: usize| {
            let chain = digits.iter().position(|&d| usize::from(d) == digit);
            chain.unwrap_or_else(|| panic!("{} has no chain at digit {digit}", base.name()))
        };
        // The value of a chain of the signature, some steps further along the chain.
        let walked = |chain: usize, to: usize| {
            let from = usize::from(digits[chain]);
            leanvm::chain(
                &param,
                leaf,
                chain,
                from,
                to,
                signed.signature.values[chain],
            )
        };

        // A chain value replaced by a later one of its chain, which anyone can compute: the
        // next one, and the end of the chain. From digit 2 the next one is the end.
        for digit in 0..LAST_POSITION {
            let chain = chain_at(digit);
            let value = walked(chain, digit + 1);
            let name = format!("next_step_digit_{digit}_{}", base.name());
            let input = base.with_signature(|s| s.values[chain] = value);
            vectors.add(base.changed(SUITE, "walked_chain", &name, root(), input));
        }
        for digit in 0..LAST_POSITION - 1 {
            let chain = chain_at(digit);
            let value = walked(chain, LAST_POSITION);
            let name = format!("end_digit_{digit}_{}", base.name());
            let input = base.with_signature(|s| s.values[chain] = value);
            vectors.add(base.changed(SUITE, "walked_chain", &name, root(), input));
        }

        for (a, b) in CHAINS_SWAPPED {
            let name = format!("chains_{a:02}_{b:02}_{}", base.name());
            let input = base.with_signature(|s| s.values.swap(a, b));
            vectors.add(base.changed(SUITE, "swapped_chain_values", &name, root(), input));
        }
        for (a, b) in LEVELS_SWAPPED {
            let name = format!("siblings_{a:02}_{b:02}_{}", base.name());
            let input = base.with_signature(|s| s.path.swap(a - 1, b - 1));
            vectors.add(base.changed(SUITE, "swapped_siblings", &name, root(), input));
        }
    }

    // A chain value replaced by the one before it, which only the signer can compute. So the
    // signatures are the ones built from chain starts.
    for leaf in super::valid::BASE_LEAVES {
        let base = valid.get(&format!("from_starts_{}", super::valid::leaf_name(leaf)));
        let one_time = valid.one_time(base.name());
        let digits = base.signed.trace().digits;
        for digit in 1..=LAST_POSITION {
            let chain = digits.iter().position(|&d| usize::from(d) == digit);
            let chain = chain.unwrap_or_else(|| panic!("no chain at digit {digit}"));
            let value = one_time.value(chain, digit - 1);
            let name = format!("step_before_digit_{digit}_{}", base.name());
            let input = base.with_signature(|s| s.values[chain] = value);
            vectors.add(base.changed(SUITE, "walked_chain", &name, root(), input));
        }
    }

    for (a, b) in PAIRS {
        for case in two_signatures(SUITE, valid.get(a), valid.get(b)) {
            vectors.add(case);
        }
    }
}
