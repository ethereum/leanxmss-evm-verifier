//! The `degenerate` suite: a key, a message and a signature of zeros, and of `0xff`.
//!
//! Neither digest is a codeword, so both stop at the codeword check, and neither reaches the
//! root of its key.

use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::leanvm::{KEY_SIZE, MESSAGE_SIZE, SIGNATURE_SIZE};

pub const SUITE: &str = "degenerate";

/// The two cases, with the byte that every field is made of.
const CASES: [(&str, u8); 2] = [("zeros", 0x00), ("ones", 0xff)];

pub fn add(vectors: &mut Vectors) {
    for (name, byte) in CASES {
        let input = Input::new(
            &[byte; KEY_SIZE],
            &[byte; MESSAGE_SIZE],
            &[byte; SIGNATURE_SIZE],
        );
        let meant = Meant::Fails(vec![Check::Codeword, Check::Root]);
        vectors.add(Case::new(
            SUITE,
            "same_byte",
            name,
            Kind::Built,
            meant,
            input,
        ));
    }
}
