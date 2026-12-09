//! The `length` suite: a field of another size, for which the spec has no answer.
//!
//! The output of these is `null`. A verifier of the EVM reads its input from calldata, where
//! bytes past the end read as zeros, so a verifier with no size check accepts a signature that
//! lost zeros at its end. A verifier that reads the first 1894 bytes of whatever it is given
//! accepts a signature with more bytes after it.

use crate::case::{Input, Meant, Vectors};
use crate::explain::Check;
use crate::leanvm::{N, SIGNATURE_SIZE};
use crate::suites::valid::Valid;

pub const SUITE: &str = "length";

/// The case of `valid` whose last sibling is zeros.
const ZERO_END: &str = "last_sibling_zeros";

/// The case of `valid` that the other cases change.
const BASE: &str = "leaf_00000000";

/// How many bytes the `longer` family adds to a signature: one, a hash value (18), a word (32),
/// 256 (same low byte as 1894), and a whole signature (1894).
const ADDED: [usize; 5] = [1, N, 32, 256, SIGNATURE_SIZE];

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let size = || Meant::Fails(vec![Check::Size]);

    // Without bytes at its end that are zeros. The last sibling is 18 zero bytes.
    let base = valid.get(ZERO_END);
    let signature = base.signed.signature.to_bytes();
    assert_eq!(signature[SIGNATURE_SIZE - N..], [0; N]);
    for (name, kept) in [
        ("without_last_byte", SIGNATURE_SIZE - 1),
        ("without_last_sibling", SIGNATURE_SIZE - N),
    ] {
        let input = Input::new(&base.signed.key, &base.signed.message, &signature[..kept]);
        vectors.add(base.changed(SUITE, "shorter", name, size(), input));
    }

    let base = valid.get(BASE);
    let (key, message) = (base.signed.key, base.signed.message);
    let signature = base.signed.signature.to_bytes();

    // With more bytes after it, of zeros and of `0xff`, and followed by itself.
    for added in ADDED {
        for (fill, byte) in [("zeros", 0x00), ("ones", 0xff)] {
            let name = format!("more_{added:04}_{fill}");
            let longer = [&signature[..], &vec![byte; added]].concat();
            let input = Input::new(&key, &message, &longer);
            vectors.add(base.changed(SUITE, "longer", &name, size(), input));
        }
    }
    let twice = [&signature[..], &signature].concat();
    let input = Input::new(&key, &message, &twice);
    vectors.add(base.changed(SUITE, "longer", "signature_twice", size(), input));

    // A key or a message of 35, 37, or 32 bytes (the old size), and no signature.
    let family = "key_or_message";
    let more = |bytes: &[u8]| [bytes, &[0]].concat();
    for (name, input) in [
        ("key_35_bytes", Input::new(&key[..35], &message, &signature)),
        (
            "key_37_bytes",
            Input::new(&more(&key), &message, &signature),
        ),
        ("key_32_bytes", Input::new(&key[..32], &message, &signature)),
        (
            "message_35_bytes",
            Input::new(&key, &message[..35], &signature),
        ),
        (
            "message_37_bytes",
            Input::new(&key, &more(&message), &signature),
        ),
        (
            "message_32_bytes",
            Input::new(&key, &message[..32], &signature),
        ),
        ("empty_signature", Input::new(&key, &message, &[])),
    ] {
        vectors.add(base.changed(SUITE, family, name, size(), input));
    }
}
