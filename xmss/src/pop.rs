//! Proofs of possession, and requests that a registration contract has to reject.
//!
//! A proof of possession is a signature at leaf 0, by the XMSS key, of
//! `M = keccak256(DOMAIN ‖ chain_id (32) ‖ bls_pubkey (48) ‖ xmss_pubkey (32))`. The registration
//! contracts of sys-asm accept a proof at leaf 0 and at no other leaf, and they check the leaf
//! themselves: the verifier that they include takes a signature at any leaf.
//!
//! The file of a chain has what a contract on that chain has to accept and to reject. sys-asm
//! has no signer, so its tests take every request from here.
//!
//!  - `proofs`: proofs that register. The first one has the high bit of the first byte of its
//!    randomizer set. That byte is right after the index, so a contract that reads one bit too
//!    many into the leaf rejects it.
//!  - `zeroLastSibling`: a proof that registers and whose last 16 bytes are zeros. A contract
//!    with no size check also accepts it without those bytes.
//!  - `leafPowersOfTwo`: for each bit `k` of the leaf index, a request that is right in
//!    everything but its leaf, which is `2^k`. The verifier accepts each one, so the contract's
//!    check of the leaf is what rejects it.
//!  - `leafSeveralBits`: the same at leaves with several bits set, which a check of the leaf
//!    that folds its bytes or its halves together takes for leaf 0.
//!  - `wrongMessage`: signatures at leaf 0 of what a wrong computation of `M` gives. Each one
//!    has a name.
//!  - `notCodeword`: requests whose digest isn't a codeword, with digits that sum to 132 and to
//!    134, and that reach the root of their key.
//!  - `wrongRoot`: requests whose digest is a codeword and that reach a root that differs from
//!    the one of their key in its first 8 bytes only, in its last 8 bytes only, and under a
//!    key of zeros.
//!  - `twoLayer`: a proof of the two-layer scheme, of 2404 bytes, which registered before.
//!  - `otherChain`: proofs for two other chains.
//!
//! Every object has `verifies`, which is what leanVM's `verify` answers for its key, its message
//! and its signature, and `registers`, which says whether a contract on the chain of the file
//! has to accept the request. It also has `pqData`, the 32 bytes that a validator's request
//! carries after the keys, which the proof doesn't sign.
//!
//! Every entry has keys of its own. A proof doesn't depend on the role: one that registers an
//! XMSS key for a BLS key works in both the validator and the builder contract.

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled;
use crate::check;
use crate::fixtures;
use crate::json::Json;
use crate::leanvm::{
    self, Answer, HEIGHT, KEY_SIZE, Key, LeafIndex, Message, N, PublicParam, RANDOMIZER_AT,
    SecretKey, TARGET_SUM,
};
use crate::threads::parallel;

/// A proof of possession is at leaf index 0, which EIP-8450 reserves for it
/// (`PQ_POSSESSION_XMSS_INDEX`).
pub const LEAF: LeafIndex = 0;

pub type BlsPubkey = [u8; 48];

/// The 32 bytes that a validator's request has between the keys and the proof.
pub type PqData = [u8; 32];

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

    /// The chain ID after this one. After the last one it is 0.
    pub fn next(self) -> Self {
        let mut word = self.0;
        for byte in word.iter_mut().rev() {
            *byte = byte.wrapping_add(1);
            if *byte != 0 {
                break;
            }
        }
        Self(word)
    }
}

/// The two other chains that a file has a proof for.
///
/// The first has the high bit of its 8 bytes set, for a contract that reads the chain ID as a
/// signed number or on fewer bytes. The second is the first with 24 more bytes above it, for a
/// contract that reads it on 8 bytes: on that chain such a contract accepts the proof of the
/// first one.
pub fn other_chains() -> [ChainId; 2] {
    let first = ChainId::from_u64(0x8102_0304_0506_0708);
    let mut word = first.word();
    for (i, byte) in word[..24].iter_mut().enumerate() {
        *byte = i as u8 + 1;
    }
    [first, ChainId(word)]
}

/// The leaves of `leafSeveralBits`: every bit, one bit in each half, and one bit in each byte.
pub const SEVERAL_BITS: [LeafIndex; 3] = [0xffff_ffff, 0x0001_0001, 0x0101_0101];

/// The name of the message, which `DOMAIN` is the hash of.
pub const DOMAIN_NAME: &[u8] = b"leanXMSS registration proof of possession v1";

/// `DOMAIN`: the hash of the name of the message.
pub fn domain() -> [u8; 32] {
    leanvm::hash(DOMAIN_NAME)
}

/// `M`: the message of a proof of possession, which binds the XMSS key to one BLS key on one
/// chain.
pub fn message(chain_id: &ChainId, bls_pubkey: &BlsPubkey, xmss_pubkey: &Key) -> Message {
    leanvm::hash(&[&domain()[..], &chain_id.word(), bls_pubkey, xmss_pubkey].concat())
}

/// The wrong computations of `M` that `wrongMessage` has an entry for, in the order of the
/// file.
pub const WRONG_MESSAGES: [&str; 15] = [
    // A part left out.
    "noDomain",
    "noChainId",
    "noBlsPubkey",
    "noXmssPubkey",
    "noParameter",
    // A part left at zero, which is what a contract hashes when it doesn't write that part to
    // memory. It isn't the message with the part left out.
    "zeroDomain",
    "zeroChainId",
    // A part in another shape.
    "swappedKeys",
    "chainIdEightBytes",
    "chainIdLittleEndian",
    "paddedBlsPubkey",
    "leftPaddedBlsPubkey",
    "domainNotHashed",
    // More hashed: the bytes that a validator's request has after the keys.
    "withPqData",
    // Another value.
    "nextChainId",
];

/// What the wrong computation `name` gives for a request.
pub fn wrong_message(
    name: &str,
    chain_id: &ChainId,
    bls_pubkey: &BlsPubkey,
    xmss_pubkey: &Key,
    pq_data: &PqData,
) -> Option<Message> {
    let (domain, chain) = (domain(), chain_id.word());
    let (bls, xmss): (&[u8], &[u8]) = (bls_pubkey, xmss_pubkey);
    let little_endian: Vec<u8> = chain.iter().rev().copied().collect();
    let next = chain_id.next().word();
    let parts: Vec<&[u8]> = match name {
        "noDomain" => vec![&chain, bls, xmss],
        "noChainId" => vec![&domain, bls, xmss],
        "noBlsPubkey" => vec![&domain, &chain, xmss],
        "noXmssPubkey" => vec![&domain, &chain, bls],
        // The root alone, which is a hash of 128 bytes in place of 144.
        "noParameter" => vec![&domain, &chain, bls, &xmss[..N]],
        "zeroDomain" => vec![&[0; 32], &chain, bls, xmss],
        "zeroChainId" => vec![&domain, &[0; 32], bls, xmss],
        "swappedKeys" => vec![&domain, &chain, xmss, bls],
        // The low 8 bytes of the word.
        "chainIdEightBytes" => vec![&domain, &chain[24..], bls, xmss],
        "chainIdLittleEndian" => vec![&domain, &little_endian, bls, xmss],
        // The BLS key in 64 bytes, in the two ways that it is padded elsewhere: with zeros
        // after it, as the deposit contract hashes it, and with zeros before it, as the
        // precompiles of the EVM take a field element.
        "paddedBlsPubkey" => vec![&domain, &chain, bls, &[0; 16], xmss],
        "leftPaddedBlsPubkey" => vec![&domain, &chain, &[0; 16], bls, xmss],
        "domainNotHashed" => vec![DOMAIN_NAME, &chain, bls, xmss],
        "withPqData" => vec![&domain, &chain, bls, xmss, pq_data],
        "nextChainId" => vec![&domain, &next, bls, xmss],
        _ => return None,
    };
    Some(leanvm::hash(&parts.concat()))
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

/// The 32 bytes of `pq_data` of an entry, drawn from its label. No byte of them is zero or
/// `0xff` by design, and the tests of the contracts send other values too.
pub fn pq_data(label: &str) -> PqData {
    labeled(&format!("pq data {label}"))
}

/// What an entry signs.
#[derive(Clone, Copy)]
enum Signs {
    /// `M`.
    Message,
    /// What a wrong computation of `M` gives.
    Wrong(&'static str),
}

/// An entry before it is signed: the label that its keys are drawn from, the chain that it is
/// for, its leaf, and what it signs.
struct Request {
    label: String,
    chain_id: ChainId,
    leaf: LeafIndex,
    signs: Signs,
}

/// An object of the file: a request to a registration contract.
struct Entry {
    name: Option<String>,
    /// The chain that the entry is for, when it isn't the one of the file.
    chain_id: Option<ChainId>,
    bls_pubkey: BlsPubkey,
    xmss_pubkey: Key,
    pq_data: PqData,
    message: Message,
    signature: Vec<u8>,
}

/// The seed of the keys of an entry. Leaf 0 of a key signs for one chain only, so the seed has
/// the chain ID in its label, and two files for two chains never share a key.
fn seed_label(chain_id: &ChainId, label: &str) -> String {
    format!("pop chain {} {label}", chain_id.to_hex())
}

impl Request {
    fn new(label: &str, chain_id: &ChainId, leaf: LeafIndex, signs: Signs) -> Self {
        Self {
            label: label.to_string(),
            chain_id: *chain_id,
            leaf,
            signs,
        }
    }

    /// Signs the request with leanVM, under a key pruned to its leaf.
    fn sign(&self) -> Entry {
        let seed = labeled(&seed_label(&self.chain_id, &self.label));
        let secret = SecretKey::over(&seed, self.leaf..=self.leaf);
        let (bls_pubkey, xmss_pubkey) = (bls_pubkey(&self.label), secret.public_key());
        let pq_data = pq_data(&self.label);
        let (name, message) = match self.signs {
            Signs::Message => (None, message(&self.chain_id, &bls_pubkey, &xmss_pubkey)),
            Signs::Wrong(name) => {
                let wrong =
                    wrong_message(name, &self.chain_id, &bls_pubkey, &xmss_pubkey, &pq_data);
                (Some(name.to_string()), wrong.unwrap())
            }
        };
        Entry {
            name,
            chain_id: None,
            bls_pubkey,
            xmss_pubkey,
            pq_data,
            message,
            signature: secret.sign(&message, self.leaf).to_bytes().to_vec(),
        }
    }
}

/// A request at leaf 0 with no secret key, built from chain starts. The root that its chains
/// reach is known before the message, which has the key in it, so the request can be made to
/// fail one check and no other.
struct Built<'a> {
    name: &'a str,
    /// What the digits of the digest sum to: 133 for a codeword.
    sum: usize,
    /// The parameter of the key, when it isn't drawn.
    param: Option<PublicParam>,
    /// Whether the last sibling is zeros.
    zero_last_sibling: bool,
    /// The key of the request, from the one that its chains reach.
    key: fn(&Key) -> Key,
}

impl Built<'_> {
    fn build(&self, chain_id: &ChainId, label: &str) -> Entry {
        let seed = seed_label(chain_id, label);
        let param = self
            .param
            .unwrap_or_else(|| build::drawn(&format!("{seed} parameter")));
        let one_time = OneTimeKey::drawn(&seed, &param, LEAF);
        let mut path = build::drawn_path(&seed);
        if self.zero_last_sibling {
            path[HEIGHT - 1] = [0; N];
        }
        let xmss_pubkey = (self.key)(&one_time.key(&path));
        assert_eq!(
            leanvm::param_of(&xmss_pubkey),
            param,
            "the digest is hashed under the parameter of the request's key"
        );
        let bls_pubkey = bls_pubkey(label);
        let message = message(chain_id, &bls_pubkey, &xmss_pubkey);
        let first = build::drawn(&format!("{seed} randomizer"));
        let pattern = Pattern::sum(self.sum);
        let randomizer = build::search_randomizer(&param, LEAF, &message, &first, pattern);
        let signature = one_time.sign(&message, &randomizer, &path);
        Entry {
            name: Some(self.name.to_string()).filter(|name| !name.is_empty()),
            chain_id: None,
            bls_pubkey,
            xmss_pubkey,
            pq_data: pq_data(label),
            message,
            signature: signature.to_bytes().to_vec(),
        }
    }
}

/// The key with the 8 bytes of its root from `at` on complemented, so that every bit of that
/// half of the root differs.
fn with_other_half(key: &Key, at: usize) -> Key {
    let mut key = *key;
    key[at..at + N / 2]
        .iter_mut()
        .for_each(|byte| *byte = !*byte);
    key
}

impl Entry {
    /// The object of the entry in the file of `chain_id`.
    fn json(&self, chain_id: &ChainId) -> Json {
        let verifies =
            leanvm::verify(&self.xmss_pubkey, &self.message, &self.signature) == Answer::True;
        let leaf = LeafIndex::from_le_bytes(self.signature[..4].try_into().unwrap());
        let registers = verifies
            && leaf == LEAF
            && self.message == message(chain_id, &self.bls_pubkey, &self.xmss_pubkey);
        let mut fields = Vec::new();
        if let Some(name) = &self.name {
            fields.push(("name", Json::string(name)));
        }
        if let Some(chain_id) = &self.chain_id {
            fields.push(("chainId", Json::string(&chain_id.to_hex())));
        }
        fields.extend([
            ("blsPubkey", Json::hex(&self.bls_pubkey)),
            ("xmssPubkey", Json::hex(&self.xmss_pubkey)),
            ("pqData", Json::hex(&self.pq_data)),
            ("message", Json::hex(&self.message)),
            ("leafIndex", Json::Number(leaf.into())),
            ("signature", Json::hex(&self.signature)),
            ("verifies", Json::Bool(verifies)),
            ("registers", Json::Bool(registers)),
        ]);
        Json::Object(
            fields
                .into_iter()
                .map(|(name, value)| (name.to_string(), value))
                .collect(),
        )
    }
}

/// The first proof of a file: the first of its labels whose signature has the high bit of the
/// first byte of its randomizer set, which half of them have.
fn first_proof(chain_id: &ChainId) -> Entry {
    (0..)
        .map(|attempt| match attempt {
            0 => "proof 0".to_string(),
            attempt => format!("proof 0 attempt {attempt}"),
        })
        .map(|label| Request::new(&label, chain_id, LEAF, Signs::Message).sign())
        .find(|entry| entry.signature[RANDOMIZER_AT] & 0x80 != 0)
        .unwrap()
}

/// The file of `chain_id`, with `proofs` proofs that register.
///
/// An entry that would be right on this chain is left out, and `leftOut` names it: the wrong
/// message that is `M` here, such as the one with a chain ID of zero on chain 0, the proof for
/// another chain when that chain is this one, and the two-layer proof on any chain but its own.
pub fn file(chain_id: &ChainId, proofs: usize) -> String {
    assert!(proofs >= 1, "a file has a proof");
    let mut left_out = Vec::new();

    // What leanVM signs, each under a key of its own, on every core.
    let request = |label: String, leaf, signs| Request::new(&label, chain_id, leaf, signs);
    let mut requests: Vec<Request> = (1..proofs)
        .map(|i| request(format!("proof {i}"), LEAF, Signs::Message))
        .collect();
    requests.extend((0..HEIGHT).map(|k| request(format!("leaf 2^{k}"), 1 << k, Signs::Message)));
    requests.extend(
        SEVERAL_BITS.map(|leaf| request(format!("leaf {leaf:#010x}"), leaf, Signs::Message)),
    );
    let several_bits_end = requests.len();
    for name in WRONG_MESSAGES {
        // The keys of the entry are known before its message, so whether the wrong message is
        // the right one on this chain is known before anything is signed.
        let entry = request(format!("wrong message {name}"), LEAF, Signs::Wrong(name));
        let seed = labeled(&seed_label(chain_id, &entry.label));
        let xmss = SecretKey::over(&seed, LEAF..=LEAF).public_key();
        let (bls, pq) = (bls_pubkey(&entry.label), pq_data(&entry.label));
        if wrong_message(name, chain_id, &bls, &xmss, &pq) == Some(message(chain_id, &bls, &xmss)) {
            left_out.push(format!("wrongMessage.{name}"));
        } else {
            requests.push(entry);
        }
    }
    let wrong_message_end = requests.len();
    let mut others = Vec::new();
    for (i, other) in other_chains().into_iter().enumerate() {
        if other == *chain_id {
            left_out.push(format!("otherChain.{}", other.to_hex()));
        } else {
            let label = format!("other chain proof {i}");
            requests.push(Request::new(&label, &other, LEAF, Signs::Message));
            others.push(other);
        }
    }

    let mut signed = parallel(&requests, Request::sign);
    let mut other_chain = signed.split_off(wrong_message_end);
    for (entry, other) in other_chain.iter_mut().zip(others) {
        entry.chain_id = Some(other);
    }
    let wrong_message = signed.split_off(several_bits_end);
    let several_bits = signed.split_off(proofs - 1 + HEIGHT);
    let powers_of_two = signed.split_off(proofs - 1);
    let mut registering = vec![first_proof(chain_id)];
    registering.extend(signed);

    // What no signer gives, built from chain starts.
    let built = |name, sum| Built {
        name,
        sum,
        param: None,
        zero_last_sibling: false,
        key: |key| *key,
    };
    let zero_last_sibling = Built {
        zero_last_sibling: true,
        ..built("", TARGET_SUM)
    }
    .build(chain_id, "zero last sibling");
    let not_codeword = [("sum132", TARGET_SUM - 1), ("sum134", TARGET_SUM + 1)]
        .map(|(name, sum)| built(name, sum).build(chain_id, &format!("not codeword {name}")));
    let wrong_root = [
        Built {
            key: |key| with_other_half(key, 0),
            ..built("firstHalf", TARGET_SUM)
        },
        Built {
            key: |key| with_other_half(key, N / 2),
            ..built("lastHalf", TARGET_SUM)
        },
        Built {
            param: Some([0; N]),
            key: |_| [0; KEY_SIZE],
            ..built("zeroKey", TARGET_SUM)
        },
    ]
    .map(|entry| entry.build(chain_id, &format!("wrong root {}", entry.name)));

    let two_layer = fixtures::two_layer();
    let two_layer = (two_layer.chain_id == *chain_id).then(|| Entry {
        name: None,
        chain_id: None,
        bls_pubkey: two_layer.bls_pubkey,
        xmss_pubkey: two_layer.xmss_pubkey,
        pq_data: pq_data("two layer"),
        message: two_layer.message,
        signature: two_layer.signature,
    });
    if two_layer.is_none() {
        left_out.push("twoLayer".to_string());
    }

    let list =
        |entries: &[Entry]| Json::Array(entries.iter().map(|entry| entry.json(chain_id)).collect());
    let mut fields = vec![
        ("chainId", Json::string(&chain_id.to_hex())),
        ("popDomain", Json::hex(&domain())),
        ("proofs", list(&registering)),
        ("zeroLastSibling", zero_last_sibling.json(chain_id)),
        ("leafPowersOfTwo", list(&powers_of_two)),
        ("leafSeveralBits", list(&several_bits)),
        ("wrongMessage", list(&wrong_message)),
        ("notCodeword", list(&not_codeword)),
        ("wrongRoot", list(&wrong_root)),
    ];
    if let Some(two_layer) = &two_layer {
        fields.push(("twoLayer", two_layer.json(chain_id)));
    }
    fields.push(("otherChain", list(&other_chain)));
    let left_out = left_out.iter().map(|name| Json::string(name)).collect();
    fields.push(("leftOut", Json::Array(left_out)));
    let file = Json::Object(
        fields
            .into_iter()
            .map(|(name, value)| (name.to_string(), value))
            .collect(),
    );

    // Each entry is what its name says, read back from the bytes of the file.
    if let Err(error) = check::proofs(&file) {
        panic!("the proofs of the chain {}: {error}", chain_id.to_hex());
    }
    file.to_text()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::{hex, unhex};
    use crate::explain::{Check, agrees};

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

    /// The chain after one, with a carry across bytes and around the end.
    #[test]
    fn the_next_chain() {
        assert_eq!(ChainId::FORGE.next(), ChainId::from_u64(31338));
        assert_eq!(ChainId::from_u64(0xff).next(), ChainId::from_u64(0x100));
        assert_eq!(
            ChainId::from_u64(u64::MAX).next(),
            ChainId::parse("0x10000000000000000").unwrap()
        );
        let max = ChainId::parse(&format!("0x{}", "f".repeat(64))).unwrap();
        assert_eq!(max.next(), ChainId::from_u64(0));
    }

    /// The two other chains: the first fits 8 bytes and has their high bit set, and the second
    /// has the same low 8 bytes under 24 bytes that aren't zero.
    #[test]
    fn the_other_chains() {
        let [first, second] = other_chains();
        assert_eq!(first.to_hex(), "0x8102030405060708");
        assert_eq!(
            second.to_hex(),
            "0x102030405060708090a0b0c0d0e0f1011121314151617188102030405060708"
        );
        assert_eq!(first.word()[..24], [0; 24]);
        assert_eq!(first.word()[24..], second.word()[24..]);
        assert!(second.word()[..24].iter().all(|&byte| byte != 0));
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

    /// Each wrong computation hashes what its name says, by the size of what it hashes and by
    /// the part that it has in another way. Every one gives another message than `M` and than
    /// every other one, on a chain whose ID isn't the same from both ends.
    #[test]
    fn the_wrong_messages() {
        let chain_id = ChainId::FORGE;
        let (bls, pq) = (bls_pubkey("wrong"), pq_data("wrong"));
        let key: Key = labeled("wrong messages key");
        let wrong = |name| wrong_message(name, &chain_id, &bls, &key, &pq).unwrap();
        let hashed = |parts: &[&[u8]]| leanvm::hash(&parts.concat());
        let (domain, chain) = (domain(), chain_id.word());
        assert_eq!(
            message(&chain_id, &bls, &key),
            hashed(&[&domain, &chain, &bls, &key])
        );

        let mut all = vec![message(&chain_id, &bls, &key)];
        all.extend(WRONG_MESSAGES.map(wrong));
        let mut sorted = all.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), 16);
        assert_eq!(wrong_message("other", &chain_id, &bls, &key, &pq), None);

        assert_eq!(wrong("noDomain"), hashed(&[&chain, &bls, &key]));
        assert_eq!(wrong("noChainId"), hashed(&[&domain, &bls, &key]));
        assert_eq!(wrong("noBlsPubkey"), hashed(&[&domain, &chain, &key]));
        assert_eq!(wrong("noXmssPubkey"), hashed(&[&domain, &chain, &bls]));
        assert_eq!(
            wrong("noParameter"),
            hashed(&[&domain, &chain, &bls, &key[..16]])
        );
        assert_eq!(wrong("zeroDomain"), hashed(&[&[0; 32], &chain, &bls, &key]));
        assert_eq!(
            wrong("zeroChainId"),
            hashed(&[&domain, &[0; 32], &bls, &key])
        );
        assert_eq!(wrong("swappedKeys"), hashed(&[&domain, &chain, &key, &bls]));
        assert_eq!(
            wrong("chainIdEightBytes"),
            hashed(&[&domain, &[0, 0, 0, 0, 0, 0, 0x7a, 0x69], &bls, &key])
        );
        let mut little_endian = [0; 32];
        little_endian[..2].copy_from_slice(&[0x69, 0x7a]);
        assert_eq!(
            wrong("chainIdLittleEndian"),
            hashed(&[&domain, &little_endian, &bls, &key])
        );
        assert_eq!(
            wrong("paddedBlsPubkey"),
            hashed(&[&domain, &chain, &bls, &[0; 16], &key])
        );
        assert_eq!(
            wrong("leftPaddedBlsPubkey"),
            hashed(&[&domain, &chain, &[0; 16], &bls, &key])
        );
        assert_eq!(
            wrong("domainNotHashed"),
            hashed(&[
                b"leanXMSS registration proof of possession v1",
                &chain,
                &bls,
                &key
            ])
        );
        assert_eq!(
            wrong("withPqData"),
            hashed(&[&domain, &chain, &bls, &key, &pq])
        );
        let mut next = chain;
        next[31] = 0x6a;
        assert_eq!(wrong("nextChainId"), hashed(&[&domain, &next, &bls, &key]));
    }

    /// The field of an entry, as bytes.
    fn bytes(entry: &Json, name: &str) -> Vec<u8> {
        entry.get(name).and_then(Json::as_bytes).unwrap()
    }

    fn entries<'a>(file: &'a Json, name: &str) -> &'a [Json] {
        file.get(name).and_then(Json::as_array).unwrap()
    }

    fn names(entries: &[Json]) -> Vec<&str> {
        let names = entries.iter().map(|entry| entry.get("name"));
        names
            .map(|name| name.and_then(Json::as_str).unwrap())
            .collect()
    }

    /// The two keys of an entry and its message, with the message that a contract on
    /// `chain_id` computes for those keys.
    fn request(chain_id: &ChainId, entry: &Json) -> (Key, Vec<u8>, Vec<u8>, Message) {
        let bls: BlsPubkey = bytes(entry, "blsPubkey").try_into().unwrap();
        let key: Key = bytes(entry, "xmssPubkey").try_into().unwrap();
        let right = message(chain_id, &bls, &key);
        (
            key,
            bytes(entry, "message"),
            bytes(entry, "signature"),
            right,
        )
    }

    /// Checks an entry whose signature verifies, from its bytes: its leaf, the message that it
    /// signs, which is `M` on `chain_id` unless `signed` gives another, and what it says of
    /// itself.
    fn check(chain_id: &ChainId, entry: &Json, leaf: LeafIndex, registers: bool) {
        let (key, signed, signature, right) = request(chain_id, entry);
        assert_eq!(entry.get("leafIndex"), Some(&Json::Number(leaf.into())));
        assert_eq!(signature[..4], leaf.to_le_bytes());
        assert_eq!(entry.get("verifies"), Some(&Json::Bool(true)));
        assert_eq!(entry.get("registers"), Some(&Json::Bool(registers)));
        assert_eq!(agrees(&key, &signed, &signature).fails, []);
        assert_eq!(bytes(entry, "pqData").len(), 32);
        if registers {
            assert_eq!((signed, leaf), (right.to_vec(), LEAF));
        }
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
        assert_eq!(json.get("leftOut"), Some(&Json::Array(vec![])));
        let Json::Object(fields) = &json else {
            panic!("the file is an object")
        };
        let fields: Vec<_> = fields.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(
            fields,
            [
                "chainId",
                "popDomain",
                "proofs",
                "zeroLastSibling",
                "leafPowersOfTwo",
                "leafSeveralBits",
                "wrongMessage",
                "notCodeword",
                "wrongRoot",
                "twoLayer",
                "otherChain",
                "leftOut"
            ]
        );

        let proofs = entries(&json, "proofs");
        assert_eq!(proofs.len(), 3);
        proofs
            .iter()
            .for_each(|proof| check(&chain_id, proof, LEAF, true));
        assert!(bytes(&proofs[0], "signature")[4] & 0x80 != 0);

        let zero_end = json.get("zeroLastSibling").unwrap();
        check(&chain_id, zero_end, LEAF, true);
        let signature = bytes(zero_end, "signature");
        assert_eq!(signature[signature.len() - 16..], [0; 16]);
        assert_ne!(
            signature[signature.len() - 32..signature.len() - 16],
            [0; 16]
        );

        let powers = entries(&json, "leafPowersOfTwo");
        assert_eq!(powers.len(), 32);
        for (k, entry) in powers.iter().enumerate() {
            check(&chain_id, entry, 1 << k, false);
            let (_, signed, _, right) = request(&chain_id, entry);
            assert_eq!(signed, right);
        }
        let several = entries(&json, "leafSeveralBits");
        assert_eq!(several.len(), 3);
        for (entry, leaf) in several.iter().zip(SEVERAL_BITS) {
            check(&chain_id, entry, leaf, false);
            let (_, signed, _, right) = request(&chain_id, entry);
            assert_eq!(signed, right);
        }

        // Each wrong message is the one of its name for the keys of its entry, and the
        // signature is of that message and not of `M`.
        let wrong = entries(&json, "wrongMessage");
        assert_eq!(names(wrong), WRONG_MESSAGES);
        for entry in wrong {
            check(&chain_id, entry, LEAF, false);
            let (key, signed, signature, right) = request(&chain_id, entry);
            let bls: BlsPubkey = bytes(entry, "blsPubkey").try_into().unwrap();
            let pq: PqData = bytes(entry, "pqData").try_into().unwrap();
            let name = entry.get("name").and_then(Json::as_str).unwrap();
            let computed = wrong_message(name, &chain_id, &bls, &key, &pq).unwrap();
            assert_eq!(signed, computed, "{name}");
            assert_ne!(signed, right, "{name}");
            assert_ne!(agrees(&key, &right, &signature).fails, [], "{name}");
        }

        // The codeword check alone rejects these, for the message of their own key.
        let not_codeword = entries(&json, "notCodeword");
        assert_eq!(names(not_codeword), ["sum132", "sum134"]);
        for (entry, sum) in not_codeword.iter().zip([132, 134]) {
            let (key, signed, signature, right) = request(&chain_id, entry);
            assert_eq!(signed, right);
            let explained = agrees(&key, &signed, &signature);
            assert_eq!(explained.fails, [Check::Codeword]);
            assert_eq!(
                (explained.trace.unwrap().sum, explained.leaf),
                (sum, Some(0))
            );
            assert_eq!(entry.get("verifies"), Some(&Json::Bool(false)));
            assert_eq!(entry.get("registers"), Some(&Json::Bool(false)));
        }

        // The root alone rejects these, in the half that the name says.
        let wrong_root = entries(&json, "wrongRoot");
        assert_eq!(names(wrong_root), ["firstHalf", "lastHalf", "zeroKey"]);
        for entry in wrong_root {
            let (key, signed, signature, right) = request(&chain_id, entry);
            assert_eq!(signed, right);
            let explained = agrees(&key, &signed, &signature);
            assert_eq!(explained.fails, [Check::Root]);
            assert_eq!(explained.leaf, Some(0));
            assert_eq!(entry.get("verifies"), Some(&Json::Bool(false)));
            assert_eq!(entry.get("registers"), Some(&Json::Bool(false)));
            let reached = explained.trace.unwrap().reached();
            let differ: Vec<bool> = (0..16).map(|i| reached[i] != key[i]).collect();
            match entry.get("name").and_then(Json::as_str).unwrap() {
                "firstHalf" => assert_eq!(differ, [[true; 8], [false; 8]].concat()),
                "lastHalf" => assert_eq!(differ, [[false; 8], [true; 8]].concat()),
                _ => {
                    assert_eq!(key, [0; 32]);
                    assert_ne!(reached, [0; 16]);
                }
            }
        }

        // The two-layer proof is for this chain, and has the old size.
        let two_layer = json.get("twoLayer").unwrap();
        let (_, signed, signature, right) = request(&chain_id, two_layer);
        assert_eq!(signed, right);
        assert_eq!(signature.len(), fixtures::TWO_LAYER_SIZE);
        assert_eq!(two_layer.get("verifies"), Some(&Json::Bool(false)));
        assert_eq!(two_layer.get("registers"), Some(&Json::Bool(false)));

        // The proofs for the other chains are right there, and not here.
        let other = entries(&json, "otherChain");
        assert_eq!(other.len(), 2);
        for (entry, other_id) in other.iter().zip(other_chains()) {
            assert_eq!(
                entry.get("chainId"),
                Some(&Json::string(&other_id.to_hex()))
            );
            check(&chain_id, entry, LEAF, false);
            let (_, signed, _, right) = request(&other_id, entry);
            assert_eq!(signed, right);
        }

        // Every entry has keys and bytes of `pq_data` of its own.
        let mut objects = Vec::new();
        json.walk(&mut |value| {
            if value.get("signature").is_some() {
                objects.push(value);
            }
        });
        assert_eq!(objects.len(), 3 + 1 + 32 + 3 + 15 + 2 + 3 + 1 + 2);
        for name in ["xmssPubkey", "blsPubkey", "pqData"] {
            let mut values: Vec<_> = objects.iter().map(|entry| bytes(entry, name)).collect();
            values.sort();
            values.dedup();
            assert_eq!(values.len(), objects.len(), "{name}");
        }
    }

    /// The first proofs of a file don't depend on how many proofs it has. Another chain has
    /// other keys, and its file says which chain it is for, also above 64 bits.
    #[test]
    fn files_of_other_chains() {
        let one = Json::parse(&file(&ChainId::FORGE, 1)).unwrap();
        let two = Json::parse(&file(&ChainId::FORGE, 2)).unwrap();
        assert_eq!(entries(&one, "proofs")[0], entries(&two, "proofs")[0]);
        for name in ["leafPowersOfTwo", "wrongMessage", "wrongRoot", "otherChain"] {
            assert_eq!(one.get(name), two.get(name), "{name}");
        }

        let wide = ChainId::parse("0x0102030405060708090a0b0c0d0e0f101112131415161718").unwrap();
        let other = Json::parse(&file(&wide, 1)).unwrap();
        assert_eq!(other.get("chainId"), Some(&Json::string(&wide.to_hex())));
        let proof = &entries(&other, "proofs")[0];
        check(&wide, proof, LEAF, true);
        assert_ne!(
            bytes(proof, "xmssPubkey"),
            bytes(&entries(&one, "proofs")[0], "xmssPubkey")
        );
        check(
            &wide,
            &entries(&other, "leafPowersOfTwo")[31],
            1 << 31,
            false,
        );
        // The built entries have other keys on another chain too, and the two-layer proof is
        // for its own chain only.
        assert_ne!(
            bytes(other.get("zeroLastSibling").unwrap(), "xmssPubkey"),
            bytes(one.get("zeroLastSibling").unwrap(), "xmssPubkey")
        );
        assert_eq!(other.get("twoLayer"), None);
        assert_eq!(
            other.get("leftOut"),
            Some(&Json::Array(vec![Json::string("twoLayer")]))
        );
        // The proofs for the other chains are the same in every file.
        assert_eq!(other.get("otherChain"), one.get("otherChain"));
    }

    /// An entry that would register on the chain of the file is left out, and the file says
    /// which: on chain 0 the messages with a chain ID of zero and with its bytes reversed, and
    /// on one of the two other chains the proof for it.
    #[test]
    fn what_is_right_on_a_chain_is_left_out() {
        let zero = Json::parse(&file(&ChainId::from_u64(0), 1)).unwrap();
        let left_out = |file: &Json| -> Vec<String> {
            let names = file.get("leftOut").and_then(Json::as_array).unwrap();
            names
                .iter()
                .map(|name| name.as_str().unwrap().to_string())
                .collect()
        };
        assert_eq!(
            left_out(&zero),
            [
                "wrongMessage.zeroChainId",
                "wrongMessage.chainIdLittleEndian",
                "twoLayer"
            ]
        );
        let wrong = names(entries(&zero, "wrongMessage"));
        assert_eq!(wrong.len(), 13);
        assert!(!wrong.contains(&"zeroChainId") && !wrong.contains(&"chainIdLittleEndian"));

        let [first, second] = other_chains();
        let on_first = Json::parse(&file(&first, 1)).unwrap();
        assert_eq!(
            left_out(&on_first),
            [
                format!("otherChain.{}", first.to_hex()),
                "twoLayer".to_string()
            ]
        );
        let other = entries(&on_first, "otherChain");
        assert_eq!(other.len(), 1);
        assert_eq!(
            other[0].get("chainId"),
            Some(&Json::string(&second.to_hex()))
        );
        // A contract that reads the chain ID on 8 bytes takes the two chains for one. The
        // proof for the second is rejected on the first, and it has the first's low 8 bytes.
        check(&first, &other[0], LEAF, false);
    }
}
