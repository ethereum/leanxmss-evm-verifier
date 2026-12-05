//! leanVM's leanXMSS. Nothing else of the generator calls leanVM, so the next change of its API
//! is a change to this file.
//!
//! It has three things: `verify` and the signer, as leanVM has them, the building blocks of a
//! verification, which `explain` and `build` put together again, and the batched hash of the
//! signer's search.

use std::collections::BTreeMap;
use std::ops::RangeInclusive;
use std::sync::Mutex;

use lean_xmss::internals as scheme;
use lean_xmss::{LeanXmssExpandedSecretKey, LeanXmssPublicKey, LeanXmssSignature};

pub use lean_xmss::internals::{Digest, PublicParam};
pub use lean_xmss::{LeafIndex, Message, SecretKey as Seed};

/// The bytes of a public key, of a message and of a signature.
pub const KEY_SIZE: usize = lean_xmss::PUB_KEY_SIZE;
pub const MESSAGE_SIZE: usize = lean_xmss::MESSAGE_LEN;
pub const SIGNATURE_SIZE: usize = lean_xmss::SIG_SIZE;
/// `n`: the bytes of a hash value.
pub const N: usize = scheme::N;
/// `v`: the chains of a one-time key.
pub const CHAINS: usize = scheme::V;
/// The last position of a chain, where its end is. A chain has the positions from 0 to this one.
pub const LAST_POSITION: usize = scheme::CHAIN_LEN - 1;
/// `T`: the sum of the digits of a codeword.
pub const TARGET_SUM: usize = scheme::TARGET_SUM;
/// `h`: the height of the tree.
pub const HEIGHT: usize = lean_xmss::LOG_LIFETIME;
/// The leaves of the tree, which a `LeafIndex` can't hold.
pub const LEAVES: u64 = 1 << HEIGHT;

pub type Randomizer = [u8; scheme::RANDOMIZER_LEN];
/// A public key: `root ‖ P`.
pub type Key = [u8; KEY_SIZE];

/// Where the parts of a signature start, after the 4 bytes of the leaf index.
pub const RANDOMIZER_AT: usize = 4;
pub const VALUES_AT: usize = RANDOMIZER_AT + scheme::RANDOMIZER_LEN;
pub const PATH_AT: usize = VALUES_AT + CHAINS * N;

const _: () = assert!(KEY_SIZE == 2 * N && MESSAGE_SIZE == 32 && N == 16);
const _: () = assert!(PATH_AT + HEIGHT * N == SIGNATURE_SIZE);

/// Keccak-256.
pub fn hash(data: &[u8]) -> [u8; 32] {
    keccak256::hash(data)
}

/// The root of a public key, which is its first half.
pub fn root_of(key: &Key) -> Digest {
    key[..N].try_into().unwrap()
}

/// The public parameter of a public key, as leanVM reads it.
pub fn param_of(key: &Key) -> PublicParam {
    *scheme::pk_public_param(&LeanXmssPublicKey::from_bytes(key))
}

/// The public key with this root and this parameter.
pub fn key_of(root: &Digest, param: &PublicParam) -> Key {
    let mut key = [0; KEY_SIZE];
    key[..N].copy_from_slice(root);
    key[N..].copy_from_slice(param);
    assert_eq!(param_of(&key), *param, "leanVM has the parameter second");
    key
}

/// The parts of a signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub leaf: LeafIndex,
    pub randomizer: Randomizer,
    /// The value of each chain, at the position that its digit gives.
    pub values: [Digest; CHAINS],
    /// The sibling of each node of the path, from the leaf up.
    pub path: [Digest; HEIGHT],
}

impl Signature {
    /// The parts of a signature, as leanVM reads them.
    pub fn from_bytes(bytes: &[u8; SIGNATURE_SIZE]) -> Self {
        let signature = LeanXmssSignature::from_bytes(bytes);
        Self {
            leaf: signature.leaf_index(),
            randomizer: *scheme::sig_randomizer(&signature),
            values: *scheme::sig_chain_values(&signature),
            path: *scheme::sig_path(&signature),
        }
    }

    /// `LE_32(idx) ‖ ρ ‖ y_0 ‖ … ‖ y_63 ‖ π_0 ‖ … ‖ π_31`. leanVM has no way to make a signature
    /// from its parts, so the bytes are laid out here, and leanVM has to read the parts back.
    pub fn to_bytes(&self) -> [u8; SIGNATURE_SIZE] {
        let mut bytes = [0; SIGNATURE_SIZE];
        bytes[..RANDOMIZER_AT].copy_from_slice(&self.leaf.to_le_bytes());
        bytes[RANDOMIZER_AT..VALUES_AT].copy_from_slice(&self.randomizer);
        bytes[VALUES_AT..PATH_AT].copy_from_slice(self.values.as_flattened());
        bytes[PATH_AT..].copy_from_slice(self.path.as_flattened());
        assert_eq!(
            Self::from_bytes(&bytes),
            *self,
            "leanVM reads another layout"
        );
        bytes
    }
}

/// The output of a case: what the spec answers for an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    True,
    False,
    /// A field has the wrong length.
    Null,
}

impl Answer {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::True => "true",
            Self::False => "false",
            Self::Null => "null",
        }
    }

    pub fn parse(text: &str) -> Option<Self> {
        [Self::True, Self::False, Self::Null]
            .into_iter()
            .find(|answer| answer.as_str() == text)
    }
}

/// What leanVM answers for an input: null for a field of the wrong length, and otherwise what
/// its `verify` returns.
pub fn verify(key: &[u8], message: &[u8], signature: &[u8]) -> Answer {
    let (Ok(key), Ok(message), Ok(signature)) = (
        <&Key>::try_from(key),
        <&Message>::try_from(message),
        <&[u8; SIGNATURE_SIZE]>::try_from(signature),
    ) else {
        return Answer::Null;
    };
    let key = LeanXmssPublicKey::from_bytes(key);
    match lean_xmss::verify(&key, message, &LeanXmssSignature::from_bytes(signature)) {
        true => Answer::True,
        false => Answer::False,
    }
}

/// A secret key over a range of leaves, from a seed.
///
/// leanVM's `key_gen` builds the key of the spec, over the 2^32 leaves, which hashes every
/// one-time key. So the keys here are pruned to the leaves they sign at. The public key of a
/// pruned key depends on its range, and it isn't the one that the spec gives for the seed.
pub struct SecretKey {
    secret: LeanXmssExpandedSecretKey,
    public: Key,
}

impl SecretKey {
    pub fn over(seed: &Seed, leaves: RangeInclusive<LeafIndex>) -> Self {
        let secret =
            LeanXmssExpandedSecretKey::pruned(seed, leaves).expect("a range with a leaf in it");
        let public = secret.public_key().to_bytes();
        Self { secret, public }
    }

    pub fn public_key(&self) -> Key {
        self.public
    }

    /// The signature of `message` at `leaf`, which leanVM's `verify` has to accept. This is the
    /// only place that signs with a secret key, and it refuses to open a one-time key at two
    /// digests.
    pub fn sign(&self, message: &Message, leaf: LeafIndex) -> Signature {
        let signature = lean_xmss::sign(&self.secret, message, leaf).to_bytes();
        assert_eq!(
            verify(&self.public, message, &signature),
            Answer::True,
            "leanVM accepts what it signs"
        );
        let signature = Signature::from_bytes(&signature);
        let param = param_of(&self.public);
        let digest = message_digest(&param, leaf, &signature.randomizer, message);
        opened(&self.public, leaf, &digest);
        signature
    }
}

/// The digest that each one-time key signed in this run, by its public key and its leaf.
static OPENED: Mutex<BTreeMap<(Key, LeafIndex), Digest>> = Mutex::new(BTreeMap::new());

/// Records that the one-time key at `leaf` of `key` signed `digest`. A one-time key that signs
/// two digests gives away enough chain values to forge with, so that is a bug of the generator
/// and it stops here. Signing the same digest again opens nothing new.
pub fn opened(key: &Key, leaf: LeafIndex, digest: &Digest) {
    let first = *OPENED
        .lock()
        .unwrap()
        .entry((*key, leaf))
        .or_insert(*digest);
    assert_eq!(
        first, *digest,
        "the one-time key at leaf {leaf:#010x} of a key signs two digests"
    );
}

/// `D = Th(P, A_msg(e), M ‖ ρ)`: the digest that the one-time key `leaf` signs.
pub fn message_digest(
    param: &PublicParam,
    leaf: LeafIndex,
    randomizer: &Randomizer,
    message: &Message,
) -> Digest {
    scheme::message_digest(param, leaf, randomizer, message)
}

/// The `v` digits of a digest, codeword or not.
pub fn digits(digest: &Digest) -> [u8; CHAINS] {
    scheme::digits(digest)
}

/// The value of chain `chain` of the one-time key `leaf` at position `to`, from its value at
/// position `from`.
pub fn chain(
    param: &PublicParam,
    leaf: LeafIndex,
    chain: usize,
    from: usize,
    to: usize,
    value: Digest,
) -> Digest {
    assert!(from <= to && to <= LAST_POSITION);
    scheme::chain(param, leaf, chain, from, to - from, value)
}

/// `Th(P, A_leaf(e), C_{0,3} ‖ … ‖ C_{v-1,3})`: the leaf of the one-time key `leaf`, from the
/// ends of its chains.
pub fn leaf_hash(param: &PublicParam, leaf: LeafIndex, ends: &[Digest; CHAINS]) -> Digest {
    let address = scheme::tweak(scheme::TWEAK_LEAF, 0, leaf);
    scheme::th(param, &address, ends.as_flattened())
}

/// `Th(P, A_node(λ, j), left ‖ right)`: node `index` of `level`, from its two children.
pub fn node(param: &PublicParam, level: usize, index: u32, children: &[Digest; 2]) -> Digest {
    let address = scheme::tweak(scheme::TWEAK_NODE, level as u32, index);
    scheme::th(param, &address, children.as_flattened())
}

/// The 16 bytes of the input of a digest that a search runs over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Searched {
    /// The randomizer.
    Randomizer,
    /// The second half of the message.
    MessageEnd,
}

/// The digests of the inputs that differ in the searched bytes only, hashed in batches as
/// leanVM's signer hashes its trials: the rest of the input is absorbed once.
pub struct Trials {
    template: [u64; keccak256::STATE_LANES],
    lane: usize,
}

impl Trials {
    /// For the input `P ‖ A_msg(e) ‖ M ‖ ρ`. What `message` or `randomizer` has in the searched
    /// bytes doesn't count.
    pub fn new(
        param: &PublicParam,
        leaf: LeafIndex,
        message: &Message,
        randomizer: &Randomizer,
        searched: Searched,
    ) -> Self {
        let address = scheme::address(&scheme::tweak(scheme::TWEAK_MSG, 0, leaf));
        let mut input = [&param[..], &address, message, randomizer].concat();
        let at = match searched {
            Searched::Randomizer => input.len() - randomizer.len(),
            Searched::MessageEnd => input.len() - randomizer.len() - N,
        };
        input[at..at + N].fill(0);
        // The searched bytes are two whole lanes of the last block.
        assert!(at % 8 == 0 && input.len() < keccak256::RATE);
        Self {
            template: keccak256::final_state(&input),
            lane: at / 8,
        }
    }

    /// The digest of the input with each of `values` in the searched bytes. Values and digests
    /// are the little-endian numbers of their 16 bytes.
    pub fn digests(&self, values: &[u128], digests: &mut [u128]) {
        keccak256::digest_halves_from(&self.template, self.lane, values, digests);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::{hex, labeled};

    fn seed_of(byte: u8) -> Seed {
        [byte; 32]
    }

    /// `pruned` gives the four public keys of leanVM's own test
    /// `pruned_public_keys_match_the_specification`, which leanVM checked against a Python
    /// implementation of the note. So this build of leanVM, on the machine that writes the
    /// vectors, is the one that leanVM tested.
    #[test]
    fn pruned_keys_are_the_ones_of_leanvms_test() {
        let leaves = [7..=7, 0..=2, 1020..=1030, u32::MAX - 2..=u32::MAX];
        let keys = [
            "0x4865de9aa688a2f952ac8fff529cdea7611acd707e4659b6efcb6cf2e5b694f3",
            "0xd062970d620b9d62d06a86fe42d174aab37639e62ea04b395ee50cb715482ffb",
            "0xebe3f836a8e87c41cbd1c12782b1d823cfae1d7d2f4df46e0b953ebce94dc4b3",
            "0x326616e24bc683119524197988ecf016132d7fdb15dec7e875d617a5dc0ae018",
        ];
        for (k, (leaves, key)) in leaves.into_iter().zip(keys).enumerate() {
            let secret = SecretKey::over(&seed_of(k as u8), leaves.clone());
            assert_eq!(hex(&secret.public_key()), key, "{leaves:?}");
        }
    }

    /// The layout of `to_bytes` is the one that leanVM reads, with each part at its offset.
    #[test]
    fn signature_layout() {
        let secret = SecretKey::over(&labeled("layout"), 0x0102_0304..=0x0102_0304);
        let message = labeled("layout message");
        let signature = secret.sign(&message, 0x0102_0304);
        let bytes = signature.to_bytes();
        assert_eq!(bytes[..4], [0x04, 0x03, 0x02, 0x01]);
        assert_eq!(bytes[RANDOMIZER_AT..VALUES_AT], signature.randomizer);
        assert_eq!(bytes[VALUES_AT..VALUES_AT + N], signature.values[0]);
        assert_eq!(bytes[PATH_AT - N..PATH_AT], signature.values[CHAINS - 1]);
        assert_eq!(bytes[PATH_AT..PATH_AT + N], signature.path[0]);
        assert_eq!(bytes[SIGNATURE_SIZE - N..], signature.path[HEIGHT - 1]);
        assert_eq!((RANDOMIZER_AT, VALUES_AT, PATH_AT), (4, 20, 1044));
        assert_eq!(Signature::from_bytes(&bytes), signature);
        assert_eq!(verify(&secret.public_key(), &message, &bytes), Answer::True);
    }

    /// A field of another length is null, whatever the other fields are.
    #[test]
    fn verify_is_null_for_another_length() {
        let secret = SecretKey::over(&labeled("lengths"), 5..=5);
        let (key, message) = (secret.public_key(), labeled("lengths message"));
        let signature = secret.sign(&message, 5).to_bytes();
        assert_eq!(verify(&key, &message, &signature), Answer::True);
        assert_eq!(verify(&key[..31], &message, &signature), Answer::Null);
        assert_eq!(
            verify(&[&key[..], &[0]].concat(), &message, &signature),
            Answer::Null
        );
        assert_eq!(verify(&key, &message[..31], &signature), Answer::Null);
        assert_eq!(
            verify(&key, &[&message[..], &[0]].concat(), &signature),
            Answer::Null
        );
        assert_eq!(
            verify(&key, &message, &signature[..SIGNATURE_SIZE - 1]),
            Answer::Null
        );
        assert_eq!(
            verify(&key, &message, &[&signature[..], &[0]].concat()),
            Answer::Null
        );
        assert_eq!(verify(&key, &message, &[]), Answer::Null);
        let mut other = message;
        other[0] ^= 1;
        assert_eq!(verify(&key, &other, &signature), Answer::False);
    }

    /// Signing a message again at its leaf opens nothing new, and signing another one there
    /// stops the generator.
    #[test]
    #[should_panic(expected = "signs two digests")]
    fn a_one_time_key_signs_one_digest() {
        let secret = SecretKey::over(&labeled("one digest"), 9..=10);
        let message = labeled("one digest message");
        assert_eq!(secret.sign(&message, 9), secret.sign(&message, 9));
        // Another leaf of the key is another one-time key.
        secret.sign(&labeled("another message"), 10);
        secret.sign(&labeled("another message"), 9);
    }

    /// The batched digests are the ones of `message_digest`, for both halves that a search runs
    /// over, at a leaf whose four index bytes differ.
    #[test]
    fn trials_are_message_digests() {
        let param: PublicParam = labeled("trials parameter")[..N].try_into().unwrap();
        let message = labeled("trials message");
        let randomizer: Randomizer = labeled("trials randomizer")[..N].try_into().unwrap();
        let leaf = 0xa5c3_7e19;
        // More values than a batch of any backend, and not a whole number of batches.
        let values: Vec<u128> = (0..37)
            .map(|i| u128::from_le_bytes(labeled(&format!("trial {i}"))[..N].try_into().unwrap()))
            .collect();
        let mut digests = vec![0; values.len()];

        Trials::new(&param, leaf, &message, &randomizer, Searched::Randomizer)
            .digests(&values, &mut digests);
        for (value, digest) in values.iter().zip(&digests) {
            let expected = message_digest(&param, leaf, &value.to_le_bytes(), &message);
            assert_eq!(digest.to_le_bytes(), expected);
        }

        Trials::new(&param, leaf, &message, &randomizer, Searched::MessageEnd)
            .digests(&values, &mut digests);
        for (value, digest) in values.iter().zip(&digests) {
            let mut tried = message;
            tried[N..].copy_from_slice(&value.to_le_bytes());
            let expected = message_digest(&param, leaf, &randomizer, &tried);
            assert_eq!(digest.to_le_bytes(), expected);
        }
    }
}
