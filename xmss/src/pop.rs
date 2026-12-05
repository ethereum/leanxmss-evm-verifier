//! Proofs of possession, and requests that a registration contract has to reject.
//!
//! A proof of possession is a signature at leaf 0, by the XMSS key, of
//! `M = keccak256(DOMAIN ‖ chain_id (32) ‖ bls_pubkey (48) ‖ xmss_pubkey (32))`. The registration
//! contracts of sys-asm accept a proof at leaf 0 and at no other leaf, and they check the leaf
//! themselves: the verifier that they include takes a signature at any leaf.
//!
//! The file of a chain has:
//!
//!  - `proofs`: proofs that register.
//!  - `leafPowersOfTwo`: for each bit `k` of the leaf index, a request that is right in
//!    everything but its leaf, which is `2^k`. The verifier accepts each one, so the contract's
//!    check of the leaf is what rejects it.
//!  - `wrongMessage`: signatures at leaf 0 of what a wrong computation of `M` gives. Each one
//!    has a name.
//!
//! Every entry has a key of its own, pruned to its leaf, and the message of that key. Each has
//! `verifies`, which is what leanVM's `verify` answers for its key, its message and its
//! signature.
//!
//! A proof doesn't depend on the role: one that registers an XMSS key for a BLS key works in
//! both the validator and the builder contract.

use crate::bytes::labeled;
use crate::json::Json;
use crate::leanvm::{self, Answer, HEIGHT, Key, LeafIndex, Message, SecretKey, Signature};
use crate::threads::parallel;

/// A proof of possession is at leaf index 0, which EIP-8450 reserves for it
/// (`PQ_POSSESSION_XMSS_INDEX`).
pub const LEAF: LeafIndex = 0;

pub type BlsPubkey = [u8; 48];

/// A chain ID, which the EVM has as a word of 32 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainId([u8; 32]);

impl ChainId {
    /// The chain ID that the forge tests run on.
    pub const FORGE: Self = Self::from_u64(31337);

    pub const fn from_u64(value: u64) -> Self {
        let mut word = [0; 32];
        let bytes = value.to_be_bytes();
        let mut i = 0;
        while i < 8 {
            word[24 + i] = bytes[i];
            i += 1;
        }
        Self(word)
    }

    /// The chain ID of a number in decimal, or in hex after `0x`, of up to 256 bits.
    pub fn parse(text: &str) -> Result<Self, String> {
        let (digits, radix) = match text.strip_prefix("0x") {
            Some(digits) => (digits, 16),
            None => (text, 10),
        };
        if digits.is_empty() {
            return Err(format!("{text:?} isn't a chain ID"));
        }
        let mut word = [0u8; 32];
        for digit in digits.chars() {
            let digit = digit
                .to_digit(radix)
                .ok_or_else(|| format!("{text:?} isn't a chain ID"))?;
            // word = word * radix + digit, from the low byte up.
            let mut carry = digit;
            for byte in word.iter_mut().rev() {
                let value = u32::from(*byte) * radix + carry;
                *byte = value as u8;
                carry = value >> 8;
            }
            if carry != 0 {
                return Err(format!("the chain ID {text} has more than 256 bits"));
            }
        }
        Ok(Self(word))
    }

    /// The big-endian word that a contract reads with `CHAINID`.
    pub fn word(self) -> [u8; 32] {
        self.0
    }

    /// The number in hex, as the files have it: `0x7a69`. A file has it as a string, since a
    /// JSON number of more than 53 bits is rounded by some readers.
    pub fn to_hex(self) -> String {
        let digits: String = self.0.iter().map(|byte| format!("{byte:02x}")).collect();
        let digits = digits.trim_start_matches('0');
        format!("0x{}", if digits.is_empty() { "0" } else { digits })
    }
}

/// `DOMAIN`: the hash of the name of the message.
pub fn domain() -> [u8; 32] {
    leanvm::hash(b"leanXMSS registration proof of possession v1")
}

/// `M`: the message of a proof of possession, which binds the XMSS key to one BLS key on one
/// chain.
pub fn message(chain_id: &ChainId, bls_pubkey: &BlsPubkey, xmss_pubkey: &Key) -> Message {
    leanvm::hash(&[&domain()[..], &chain_id.word(), bls_pubkey, xmss_pubkey].concat())
}

/// 48 bytes drawn from a label, standing in for a BLS public key. The registration contracts
/// don't check that it is a valid one.
pub fn bls_pubkey(label: &str) -> BlsPubkey {
    let high = labeled(&format!("BLS key {label}"));
    let mut pubkey = [0; 48];
    pubkey[..32].copy_from_slice(&high);
    pubkey[32..].copy_from_slice(&leanvm::hash(&high)[..16]);
    pubkey
}

/// What an entry signs.
#[derive(Clone, Copy)]
enum Signs {
    /// `M`.
    Message,
    /// `M` without the domain: `keccak256(chain_id ‖ bls_pubkey ‖ xmss_pubkey)`.
    NoDomain,
}

/// An entry before it is signed: the label that its two keys are drawn from, its leaf, and what
/// it signs. `name` is for an entry that the file names.
struct Request {
    label: String,
    name: Option<&'static str>,
    leaf: LeafIndex,
    signs: Signs,
}

/// An object of the file: a signature with the keys that it is meant to bind.
struct Entry {
    name: Option<&'static str>,
    bls_pubkey: BlsPubkey,
    xmss_pubkey: Key,
    message: Message,
    signature: Signature,
}

impl Entry {
    /// Signs a request for a chain. Leaf 0 of a key signs for one chain only, so the seed of
    /// the key has the chain ID in its label, and two files for two chains never share a key.
    fn sign(chain_id: &ChainId, request: &Request) -> Self {
        let seed = labeled(&format!(
            "pop chain {} {}",
            chain_id.to_hex(),
            request.label
        ));
        let secret = SecretKey::over(&seed, request.leaf..=request.leaf);
        let (bls_pubkey, xmss_pubkey) = (bls_pubkey(&request.label), secret.public_key());
        let message = match request.signs {
            Signs::Message => message(chain_id, &bls_pubkey, &xmss_pubkey),
            Signs::NoDomain => {
                leanvm::hash(&[&chain_id.word()[..], &bls_pubkey, &xmss_pubkey].concat())
            }
        };
        Self {
            name: request.name,
            bls_pubkey,
            xmss_pubkey,
            message,
            signature: secret.sign(&message, request.leaf),
        }
    }

    fn json(&self) -> Json {
        let signature = self.signature.to_bytes();
        let verifies = leanvm::verify(&self.xmss_pubkey, &self.message, &signature);
        let mut fields = Vec::new();
        if let Some(name) = self.name {
            fields.push(("name", Json::string(name)));
        }
        fields.extend([
            ("blsPubkey", Json::hex(&self.bls_pubkey)),
            ("xmssPubkey", Json::hex(&self.xmss_pubkey)),
            ("message", Json::hex(&self.message)),
            ("leafIndex", Json::Number(self.signature.leaf.into())),
            ("signature", Json::hex(&signature)),
            ("verifies", Json::Bool(verifies == Answer::True)),
        ]);
        Json::Object(
            fields
                .into_iter()
                .map(|(name, value)| (name.to_string(), value))
                .collect(),
        )
    }
}

/// The file of `chain_id`, with `proofs` proofs that register.
pub fn file(chain_id: &ChainId, proofs: usize) -> String {
    let request = |label: String, leaf, signs| Request {
        label,
        name: None,
        leaf,
        signs,
    };
    let mut requests: Vec<Request> = (0..proofs)
        .map(|i| request(format!("proof {i}"), LEAF, Signs::Message))
        .collect();
    requests.extend((0..HEIGHT).map(|k| request(format!("leaf 2^{k}"), 1 << k, Signs::Message)));
    requests.push(Request {
        name: Some("noDomain"),
        ..request("no domain".to_string(), LEAF, Signs::NoDomain)
    });

    let mut entries = parallel(&requests, |request| Entry::sign(chain_id, request).json());
    let wrong_message = entries.split_off(proofs + HEIGHT);
    let leaf_powers_of_two = entries.split_off(proofs);
    Json::object([
        ("chainId", Json::string(&chain_id.to_hex())),
        ("popDomain", Json::hex(&domain())),
        ("proofs", Json::Array(entries)),
        ("leafPowersOfTwo", Json::Array(leaf_powers_of_two)),
        ("wrongMessage", Json::Array(wrong_message)),
    ])
    .to_text()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::{hex, unhex};
    use crate::explain::agrees;

    #[test]
    fn chain_ids_in_decimal_and_in_hex() {
        assert_eq!(ChainId::parse("31337"), Ok(ChainId::FORGE));
        assert_eq!(ChainId::parse("0x7a69"), Ok(ChainId::FORGE));
        assert_eq!(ChainId::parse("0x00007A69"), Ok(ChainId::FORGE));
        assert_eq!(ChainId::FORGE.to_hex(), "0x7a69");
        assert_eq!(ChainId::FORGE.word()[30..], [0x7a, 0x69]);
        assert_eq!(ChainId::FORGE.word()[..30], [0; 30]);
        assert_eq!(ChainId::parse("0").unwrap().to_hex(), "0x0");
        assert_eq!(ChainId::parse("0x0").unwrap().word(), [0; 32]);
        assert_eq!(
            ChainId::parse("18446744073709551615"),
            Ok(ChainId::from_u64(u64::MAX))
        );

        // A chain ID with its high bit set, and one above 64 bits, which a `u64` can't hold.
        let high = ChainId::parse("0x8102030405060708").unwrap();
        assert_eq!(high, ChainId::parse("9295995896645158664").unwrap());
        let wide = "0x0102030405060708090a0b0c0d0e0f101112131415161718";
        let wide_id = ChainId::parse(wide).unwrap();
        assert_eq!(wide_id.to_hex(), wide.replace("0x0", "0x"));
        assert_eq!(hex(&wide_id.word()[8..]), wide);

        // The largest word, in both forms, and one more.
        let max = format!("0x{}", "f".repeat(64));
        let decimal =
            "115792089237316195423570985008687907853269984665640564039457584007913129639935";
        assert_eq!(ChainId::parse(&max).unwrap().word(), [0xff; 32]);
        assert_eq!(ChainId::parse(decimal).unwrap().word(), [0xff; 32]);
        let more = "115792089237316195423570985008687907853269984665640564039457584007913129639936";
        assert!(ChainId::parse(more).is_err());
        assert!(ChainId::parse(&format!("0x1{}", "0".repeat(64))).is_err());
        for bad in ["", "0x", "-1", "1 ", "12a", "0xg", "+1"] {
            assert!(ChainId::parse(bad).is_err(), "{bad:?}");
        }
    }

    /// The message for chain 31337, the BLS key of the label `full key` and leanVM's test key.
    /// It is the one that the plan of this work asks leanVM to sign at leaf 0 of that key, so
    /// the BLS key of a label and the message stay what they were when it was computed.
    #[test]
    fn message_of_the_full_key() {
        let key = unhex("0xcfb345159c8d9311cc9f406bb974188b2a9037276d70c0ba1d31ce36b3a0d51d");
        let key: Key = key.unwrap().try_into().unwrap();
        assert_eq!(
            hex(&message(&ChainId::FORGE, &bls_pubkey("full key"), &key)),
            "0x6a26205d68cd7c627b36bdc82a32bdc56c1b2d0973dde428f737f387a1ccdfca"
        );
        assert_eq!(
            hex(&domain()),
            hex(&leanvm::hash(
                b"leanXMSS registration proof of possession v1"
            ))
        );
    }

    /// The field of an entry, as bytes.
    fn bytes(entry: &Json, name: &str) -> Vec<u8> {
        entry.get(name).and_then(Json::as_bytes).unwrap()
    }

    fn entries<'a>(file: &'a Json, name: &str) -> &'a [Json] {
        file.get(name).and_then(Json::as_array).unwrap()
    }

    /// Checks an entry from its bytes: its message is the one of its keys on `chain_id`, or the
    /// one without the domain, its signature is at `leaf`, and it verifies as the entry says.
    fn check(chain_id: &ChainId, entry: &Json, leaf: LeafIndex, no_domain: bool) {
        let bls: BlsPubkey = bytes(entry, "blsPubkey").try_into().unwrap();
        let key: Key = bytes(entry, "xmssPubkey").try_into().unwrap();
        let signed = bytes(entry, "message");
        let signature = bytes(entry, "signature");
        let right = message(chain_id, &bls, &key);
        let without = leanvm::hash(&[&chain_id.word()[..], &bls, &key].concat());
        assert_eq!(signed, if no_domain { without } else { right });
        assert_eq!(entry.get("leafIndex"), Some(&Json::Number(leaf.into())));
        assert_eq!(signature[..4], leaf.to_le_bytes());
        assert_eq!(entry.get("verifies"), Some(&Json::Bool(true)));
        assert_eq!(agrees(&key, &signed, &signature).fails, []);
        // It is a signature of the message next to it, and of no other.
        assert_ne!(
            agrees(&key, if no_domain { &right } else { &without }, &signature).fails,
            []
        );
    }

    /// The file of a chain has what its fields say, and two runs give the same bytes.
    #[test]
    fn the_file_of_a_chain() {
        let chain_id = ChainId::FORGE;
        let text = file(&chain_id, 3);
        assert_eq!(file(&chain_id, 3), text);
        let json = Json::parse(&text).unwrap();
        assert_eq!(json.get("chainId"), Some(&Json::string("0x7a69")));
        assert_eq!(bytes(&json, "popDomain"), domain());

        let proofs = entries(&json, "proofs");
        assert_eq!(proofs.len(), 3);
        proofs
            .iter()
            .for_each(|proof| check(&chain_id, proof, LEAF, false));

        let powers = entries(&json, "leafPowersOfTwo");
        assert_eq!(powers.len(), 32);
        for (k, entry) in powers.iter().enumerate() {
            check(&chain_id, entry, 1 << k, false);
        }

        let wrong = entries(&json, "wrongMessage");
        assert_eq!(wrong.len(), 1);
        assert_eq!(wrong[0].get("name"), Some(&Json::string("noDomain")));
        check(&chain_id, &wrong[0], LEAF, true);

        // Every entry has keys of its own.
        let mut keys: Vec<_> = [proofs, powers, wrong]
            .concat()
            .iter()
            .flat_map(|entry| [bytes(entry, "xmssPubkey"), bytes(entry, "blsPubkey")])
            .collect();
        keys.sort();
        keys.dedup();
        assert_eq!(keys.len(), 2 * 36);
    }

    /// The first proofs of a file don't depend on how many proofs it has. Another chain has
    /// other keys, and its file says which chain it is for, also above 64 bits.
    #[test]
    fn files_of_other_chains() {
        let one = Json::parse(&file(&ChainId::FORGE, 1)).unwrap();
        let two = Json::parse(&file(&ChainId::FORGE, 2)).unwrap();
        assert_eq!(entries(&one, "proofs")[0], entries(&two, "proofs")[0]);
        assert_eq!(one.get("leafPowersOfTwo"), two.get("leafPowersOfTwo"));

        let wide = ChainId::parse("0x0102030405060708090a0b0c0d0e0f101112131415161718").unwrap();
        let other = Json::parse(&file(&wide, 1)).unwrap();
        assert_eq!(other.get("chainId"), Some(&Json::string(&wide.to_hex())));
        let proof = &entries(&other, "proofs")[0];
        check(&wide, proof, LEAF, false);
        assert_ne!(
            bytes(proof, "xmssPubkey"),
            bytes(&entries(&one, "proofs")[0], "xmssPubkey")
        );
        assert_eq!(
            bytes(proof, "blsPubkey"),
            bytes(&entries(&one, "proofs")[0], "blsPubkey")
        );
        check(
            &wide,
            &entries(&other, "leafPowersOfTwo")[31],
            1 << 31,
            false,
        );
    }
}
