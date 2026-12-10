//! Bytes as hex text, and bytes drawn from a label.

use crate::leanvm::{self, Message, hash};

/// The bytes as a `0x` hex string, in lower case.
pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut text = String::with_capacity(2 + 2 * bytes.len());
    text.push_str("0x");
    for byte in bytes {
        text.push(DIGITS[usize::from(byte >> 4)] as char);
        text.push(DIGITS[usize::from(byte & 15)] as char);
    }
    text
}

/// The bytes of a `0x` hex string. The digits are in lower case, as every file here has them and
/// as the other loaders expect.
pub fn unhex(text: &str) -> Result<Vec<u8>, String> {
    let digits = text
        .strip_prefix("0x")
        .ok_or("a hex string starts with 0x")?
        .as_bytes();
    if digits.len() % 2 != 0 {
        return Err("a hex string has two digits per byte".to_string());
    }
    let nibble = |digit: u8| match digit {
        b'0'..=b'9' => Ok(digit - b'0'),
        b'a'..=b'f' => Ok(digit - b'a' + 10),
        _ => Err(format!(
            "{:?} isn't a hex digit in lower case",
            digit as char
        )),
    };
    digits
        .chunks(2)
        .map(|pair| Ok(16 * nibble(pair[0])? + nibble(pair[1])?))
        .collect()
}

/// 32 bytes drawn from a label: its hash, after the name of this repository. Every seed and
/// value that the generator makes up comes from one, so none of them is a secret, and a run
/// gives the bytes of the run before.
pub fn labeled(label: &str) -> [u8; 32] {
    hash(format!("leanxmss-evm-verifier {label}").as_bytes())
}

/// `K` bytes drawn from a label: SHAKE256 of the label after the name of this repository.
pub fn labeled_bytes<const K: usize>(label: &str) -> [u8; K] {
    let mut out = [0; K];
    leanvm::shake256(
        &[format!("leanxmss-evm-verifier {label}").as_bytes()],
        &mut out,
    );
    out
}

/// 36 bytes drawn from a label, for a message: SHAKE256 of the label after the name of this
/// repository.
pub fn labeled_message(label: &str) -> Message {
    labeled_bytes(label)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::leanvm::MESSAGE_SIZE;

    #[test]
    fn hex_and_back() {
        let bytes: Vec<u8> = (0..=255).collect();
        assert_eq!(unhex(&hex(&bytes)).unwrap(), bytes);
        assert_eq!(hex(&[]), "0x");
        assert_eq!(unhex("0x").unwrap(), Vec::<u8>::new());
        assert_eq!(hex(&[0x00, 0x7a, 0xff]), "0x007aff");
    }

    /// What isn't a hex string as the files have them: no prefix, half a byte, upper case, and
    /// the sign that `from_str_radix` takes.
    #[test]
    fn unhex_rejects() {
        for text in ["", "00", "0x0", "0xAB", "0x+1", "0x0g", "0X00"] {
            assert!(unhex(text).is_err(), "{text}");
        }
    }

    /// The label of the keys that signed the first vectors of this repository, so a seed is
    /// still the hash that it was.
    #[test]
    fn labeled_is_the_hash_after_the_name() {
        assert_eq!(
            labeled("test key A"),
            hash(b"leanxmss-evm-verifier test key A")
        );
    }

    /// `labeled_message` is deterministic and domain-separated from `labeled`.
    #[test]
    fn labeled_message_is_shake256_after_the_name() {
        let mut expected = [0; MESSAGE_SIZE];
        leanvm::shake256(&[b"leanxmss-evm-verifier test message"], &mut expected);
        assert_eq!(labeled_message("test message"), expected);
        assert_ne!(
            &labeled_message("test message")[..32],
            &labeled("test message")[..]
        );
    }
}
