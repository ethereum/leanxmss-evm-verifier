//! The `leaf_index` suite: a signature that verifies, with another leaf index.
//!
//! The index is in the address of every hash of a verification, so a verifier that ignores a
//! bit of it, or reads its bytes in another order, accepts one of these.

use crate::case::{Meant, Vectors};
use crate::leanvm::HEIGHT;
use crate::suites::valid::Valid;

pub const SUITE: &str = "leaf_index";

/// The leaf of the case whose index bytes are reversed. Its four bytes differ.
const REVERSED: &str = "leaf_01020304";

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    for base in valid.bases() {
        for bit in 0..HEIGHT {
            let name = format!("bit_{bit:02}_{}", base.name());
            let input = base.with_signature(|signature| signature.leaf ^= 1 << bit);
            vectors.add(base.changed(SUITE, "changed_bit", &name, Meant::Rejected, input));
        }
    }

    let base = valid.get(REVERSED);
    let name = format!("reversed_{}", base.name());
    let input = base.with_signature(|signature| signature.leaf = signature.leaf.swap_bytes());
    vectors.add(base.changed(SUITE, "reversed_bytes", &name, Meant::Rejected, input));
}
