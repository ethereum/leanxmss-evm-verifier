//! What the generator can't sign, read from `xmss/fixtures/` and checked before any suite uses
//! it.
//!
//! `two_layer.json` is a proof of possession of the two-layer scheme, which leanVM signed before
//! leanXMSS went back to one tree. It registered in the contracts of that time, and the leanVM of
//! today can't sign it again. It gives the cases of the old size: a contract or a verifier that
//! still takes 2404 bytes accepts it.

use std::fs;
use std::path::{Path, PathBuf};

use crate::bytes::hex;
use crate::json::Json;
use crate::leanvm::{self, Answer, Key, Message, SIGNATURE_SIZE};
use crate::pop::{self, BlsPubkey, ChainId};

/// The bytes of a two-layer signature.
pub const TWO_LAYER_SIZE: usize = 2404;

/// The Keccak-256 of the two-layer signature. The leanVM of today can't say that those bytes
/// verified, so this is what says that they are the ones that did.
const TWO_LAYER_HASH: &str = "0xb68be30929fef03826bbc033e76b65be5bea281ccf541716f2321f6fb38bebe6";

/// A two-layer proof of possession that registered.
#[derive(Clone, Debug)]
pub struct TwoLayer {
    pub chain_id: ChainId,
    pub bls_pubkey: BlsPubkey,
    pub xmss_pubkey: Key,
    pub message: Message,
    pub signature: Vec<u8>,
}

fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures")
}

/// The two-layer proof of `xmss/fixtures/two_layer.json`.
pub fn two_layer() -> TwoLayer {
    let path = dir().join("two_layer.json");
    let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    parse_two_layer(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Reads the fixture and checks what can be checked of it today:
///
///  - its fields have their sizes, and the signature is the bytes with the hash above,
///  - its message is `M` for its chain ID and its two keys,
///  - its signature is at leaf 0, where a proof is,
///  - for the scheme of today the whole signature has the wrong size, and its first 1556 bytes
///    don't verify.
fn parse_two_layer(text: &str) -> Result<TwoLayer, String> {
    let json = Json::parse(text)?;
    let field = |name: &str| json.get(name).ok_or(format!("no field {name}"));
    let bytes = |name: &str| field(name)?.as_bytes().ok_or(format!("{name} isn't hex"));
    let sized = |name: &str, size: usize| {
        let bytes = bytes(name)?;
        match bytes.len() == size {
            true => Ok(bytes),
            false => Err(format!("{name} isn't {size} bytes")),
        }
    };

    let chain_id = field("chainId")?.as_str().ok_or("chainId isn't a string")?;
    let proof = TwoLayer {
        chain_id: ChainId::parse(chain_id)?,
        bls_pubkey: sized("blsPubkey", 48)?.try_into().unwrap(),
        xmss_pubkey: sized("xmssPubkey", leanvm::KEY_SIZE)?.try_into().unwrap(),
        message: sized("message", leanvm::MESSAGE_SIZE)?.try_into().unwrap(),
        signature: sized("signature", TWO_LAYER_SIZE)?,
    };

    if hex(&leanvm::hash(&proof.signature)) != TWO_LAYER_HASH {
        return Err("the signature isn't the one that verified".to_string());
    }
    if proof.message != pop::message(&proof.chain_id, &proof.bls_pubkey, &proof.xmss_pubkey) {
        return Err("the message isn't the one of the chain ID and the two keys".to_string());
    }
    if proof.signature[..4] != pop::LEAF.to_le_bytes() {
        return Err("the signature isn't at leaf 0".to_string());
    }
    let verify = |signature| leanvm::verify(&proof.xmss_pubkey, &proof.message, signature);
    if verify(&proof.signature[..]) != Answer::Null {
        return Err("the signature has the size of the scheme of today".to_string());
    }
    if verify(&proof.signature[..SIGNATURE_SIZE]) != Answer::False {
        return Err("the first 1556 bytes of the signature verify".to_string());
    }
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_two_layer_proof_is_the_committed_one() {
        let proof = two_layer();
        assert_eq!(proof.chain_id, ChainId::FORGE);
        assert_eq!(proof.signature.len(), TWO_LAYER_SIZE);
    }

    /// A fixture with a changed field is refused, whichever field it is.
    #[test]
    fn a_changed_fixture_is_refused() {
        let text = fs::read_to_string(dir().join("two_layer.json")).unwrap();
        assert!(parse_two_layer(&text).is_ok());
        let json = Json::parse(&text).unwrap();
        for name in ["chainId", "blsPubkey", "xmssPubkey", "message", "signature"] {
            let value = json.get(name).unwrap().as_str().unwrap();
            // The last hex digit, changed in one bit.
            let last = value.chars().last().unwrap();
            let other = if last == '0' { '1' } else { '0' };
            let changed = format!("{}{other}", &value[..value.len() - 1]);
            let text = text.replace(&format!("\"{value}\""), &format!("\"{changed}\""));
            assert!(parse_two_layer(&text).is_err(), "{name}");
            let text = text.replace(&format!("\"{changed}\""), "\"0x\"");
            assert!(parse_two_layer(&text).is_err(), "{name} of no bytes");
        }
        assert!(parse_two_layer(&text.replace("\"message\"", "\"signed\"")).is_err());
        assert!(parse_two_layer("{}").is_err());
        assert!(parse_two_layer("").is_err());
    }
}
