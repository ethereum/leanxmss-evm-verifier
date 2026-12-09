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

pub use lean_xmss::internals::{Digest, PublicParam, SkPrf};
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

const _: () = assert!(
    KEY_SIZE == 2 * N
        && MESSAGE_SIZE == 36
        && N == 18
        && CHAINS == 72
        && TARGET_SUM == 147
        && SIGNATURE_SIZE == 1894
);
const _: () = assert!(RANDOMIZER_AT == 4 && VALUES_AT == 22 && PATH_AT == 1318);
const _: () = assert!(PATH_AT + HEIGHT * N == SIGNATURE_SIZE);

/// Keccak-256.
pub fn hash(data: &[u8]) -> [u8; 32] {
    keccak256::hash(data)
}

/// SHAKE256.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    keccak256::shake256(parts, out);
}

/// `(base + c) mod 2^144`, read big-endian, as leanVM's signer grinds randomizers.
pub fn be144_add(base: &Digest, c: u64) -> Digest {
    let (high, low) = base.split_first_chunk::<2>().unwrap();
    let (low, carry) = u128::from_be_bytes(*low.as_array().unwrap()).overflowing_add(c.into());
    let high = u16::from_be_bytes(*high).wrapping_add(carry.into());
    let mut out = [0; N];
    out[..2].copy_from_slice(&high.to_be_bytes());
    out[2..].copy_from_slice(&low.to_be_bytes());
    out
}

/// The root of a public key, as leanVM reads it.
pub fn root_of(key: &Key) -> Digest {
    *scheme::pk_root(&LeanXmssPublicKey::from_bytes(key))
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
    assert_eq!(root_of(&key), *root, "leanVM has the root first");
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

    /// `LE_32(e) ‖ R ‖ y_0 ‖ … ‖ y_71 ‖ π_0 ‖ … ‖ π_31`. leanVM has no way to make a signature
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
        let root = root_of(&self.public);
        let param = param_of(&self.public);
        let digest = message_digest(&signature.randomizer, &param, &root, leaf, message);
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

/// `⌊Keccak(R ‖ P ‖ root ‖ M' ‖ BE_32(e))⌋_18`: the first 18 bytes of the digest that the
/// one-time key `leaf` signs.
pub fn message_digest(
    randomizer: &Randomizer,
    param: &PublicParam,
    root: &Digest,
    leaf: LeafIndex,
    message: &Message,
) -> Digest {
    scheme::message_digest(randomizer, param, root, leaf, message)[..N]
        .try_into()
        .unwrap()
}

/// The `v` digits of a digest, most significant first, codeword or not.
pub fn digits(digest: &Digest) -> [u8; CHAINS] {
    let mut full = [0; keccak256::OUT_LEN];
    full[..N].copy_from_slice(digest);
    scheme::digits(&full)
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

/// `Th(P, A(0, 0, 1, e, 0, 0), C_{0,3} ‖ … ‖ C_{71,3})`: the leaf of the one-time key `leaf`,
/// from the ends of its chains.
pub fn leaf_hash(param: &PublicParam, leaf: LeafIndex, ends: &[Digest; CHAINS]) -> Digest {
    scheme::wots_pk(param, leaf, ends)
}

/// `Th(P, A(0, 0, 2, 0, λ, j), left ‖ right)`: node `index` of `level`, from its two children.
pub fn node(param: &PublicParam, level: usize, index: u32, children: &[Digest; 2]) -> Digest {
    scheme::node(param, level, index, children)
}

/// The bytes that each hash of a verification takes, laid out here from leanVM's address and
/// framing. `th_of` of each one is the value that leanVM's function gives, and the traces say
/// so for every input they record.
pub mod inputs {
    use super::{CHAINS, Digest, LeafIndex, Message, PublicParam, Randomizer, scheme};

    fn addressed(param: &PublicParam, adrs: &scheme::Adrs, payload: &[u8]) -> Vec<u8> {
        [&param[..], adrs, payload].concat()
    }

    /// `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`, of 122 bytes.
    pub fn digest(
        randomizer: &Randomizer,
        param: &PublicParam,
        root: &Digest,
        leaf: LeafIndex,
        message: &Message,
    ) -> Vec<u8> {
        scheme::digest_input(randomizer, param, root, leaf, message).to_vec()
    }

    /// `P ‖ A(0, 0, 0, e, chain, from) ‖ value`, of 58 bytes: the step of a chain that leaves
    /// the position `from`.
    pub fn chain_step(
        param: &PublicParam,
        leaf: LeafIndex,
        chain: usize,
        from: usize,
        value: &Digest,
    ) -> Vec<u8> {
        addressed(param, &scheme::chain_adrs(leaf, chain, from), value)
    }

    /// `P ‖ A(0, 0, 1, e, 0, 0) ‖ C_0 ‖ … ‖ C_71`, of 1336 bytes.
    pub fn leaf(param: &PublicParam, leaf: LeafIndex, ends: &[Digest; CHAINS]) -> Vec<u8> {
        addressed(param, &scheme::wots_pk_adrs(leaf), ends.as_flattened())
    }

    /// `P ‖ A(0, 0, 2, 0, level, index) ‖ left ‖ right`, of 76 bytes.
    pub fn node(param: &PublicParam, level: usize, index: u32, children: &[Digest; 2]) -> Vec<u8> {
        addressed(
            param,
            &scheme::node_adrs(level, index),
            children.as_flattened(),
        )
    }
}

/// `⌊Keccak(input)⌋_18`: the first 18 bytes of the Keccak-256 of `input`.
pub fn th_of(input: &[u8]) -> Digest {
    hash(input)[..N].try_into().unwrap()
}

/// What a signer derives from a seed, in the lines of leanVM that aren't public: the starts of
/// the chains of a one-time key (`wots_secrets`) and the first randomizer that it tries
/// (`first_randomizer`).
///
/// The generator needs them for one signature, at the leaf next to leanVM's test signature
/// under leanVM's test key. That key is over the 2^32 leaves, so no key of ours can sign there,
/// but its seed is public and the path of leanVM's signature has the siblings. A wrong copy of
/// these lines can't pass: the signature has to verify under leanVM's public key, and the tests
/// compare both functions with what leanVM's `sign` gives under keys that it can build.
pub mod from_seed {
    use std::ops::RangeInclusive;

    use super::{
        CHAINS, Digest, LeafIndex, Message, N, PublicParam, Randomizer, Seed, SkPrf, scheme,
    };

    /// The public parameter and `SK.prf` of the key of `seed` over `leaves`.
    pub fn key_values(seed: &Seed, leaves: &RangeInclusive<LeafIndex>) -> (PublicParam, SkPrf) {
        scheme::key_values(seed, leaves)
    }

    /// The public parameter and `SK.prf` of the key of `seed` over the 2^32 leaves, the key of
    /// the spec.
    pub fn full_param(seed: &Seed) -> (PublicParam, SkPrf) {
        key_values(seed, &(0..=LeafIndex::MAX))
    }

    /// The value at position 0 of each chain of the one-time key `leaf`:
    /// `SHAKE_{72n}(P ‖ A(0, 0, 5, e, 0, 0) ‖ S)`.
    pub fn chain_starts(param: &PublicParam, seed: &Seed, leaf: LeafIndex) -> [Digest; CHAINS] {
        let mut starts = [[0; N]; CHAINS];
        keccak256::shake256(
            &[
                param,
                &scheme::adrs(scheme::ADRS_WOTS_PRF, leaf, 0, 0),
                seed,
            ],
            starts.as_flattened_mut(),
        );
        starts
    }

    /// The first randomizer that the one-time key `leaf` tries for `message`:
    /// `⌊Keccak(SK.prf ‖ P ‖ FRAME ‖ M ‖ BE_32(e))⌋_18`.
    pub fn first_randomizer(
        sk_prf: &SkPrf,
        param: &PublicParam,
        leaf: LeafIndex,
        message: &Message,
    ) -> Randomizer {
        let mut hasher = keccak256::Hasher::new();
        let output = hasher
            .update(sk_prf)
            .update(param)
            .update(&scheme::FRAME)
            .update(message)
            .update(&leaf.to_be_bytes())
            .finalize();
        output[..N].try_into().unwrap()
    }
}

/// The 18 bytes of the input of a digest that a search runs over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Searched {
    /// The randomizer (`0..18`).
    Randomizer,
    /// The second half of the 36-byte message (`100..118` in the 122-byte digest input).
    MessageEnd,
}

/// The digests of the inputs that differ in the searched bytes only, hashed in batches via
/// `keccak256::hash_many`, as leanVM's signer hashes its trials.
pub struct Trials {
    base: [u8; scheme::DIGEST_INPUT_LEN],
    at: usize,
}

impl Trials {
    /// For the input `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE_32(e)`. What `message` or `randomizer` has
    /// in the searched bytes doesn't count.
    pub fn new(
        param: &PublicParam,
        root: &Digest,
        leaf: LeafIndex,
        message: &Message,
        randomizer: &Randomizer,
        searched: Searched,
    ) -> Self {
        let base = scheme::digest_input(randomizer, param, root, leaf, message);
        let at = match searched {
            Searched::Randomizer => 0,
            Searched::MessageEnd => 3 * N + scheme::FRAME.len() + N,
        };
        const _: () = assert!(3 * N + scheme::FRAME.len() + N == 100);
        const _: () = assert!(100 + N + 4 == scheme::DIGEST_INPUT_LEN);
        Self { base, at }
    }

    /// The digest of the input with each of `values` in the searched bytes.
    pub fn digests(&self, values: &[Digest], digests: &mut [Digest]) {
        assert_eq!(values.len(), digests.len());
        const CHUNK: usize = 64;
        let mut inputs = [self.base; CHUNK];
        let mut out = [[0u8; keccak256::OUT_LEN]; CHUNK];
        for (vals, digs) in values.chunks(CHUNK).zip(digests.chunks_mut(CHUNK)) {
            let n = vals.len();
            for (input, value) in inputs[..n].iter_mut().zip(vals) {
                input[self.at..self.at + N].copy_from_slice(value);
            }
            keccak256::hash_many(
                inputs[..n].as_flattened(),
                scheme::DIGEST_INPUT_LEN,
                out[..n].as_flattened_mut(),
            );
            for (digest, hash) in digs.iter_mut().zip(&out[..n]) {
                digest.copy_from_slice(&hash[..N]);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::{hex, labeled, labeled_message};

    fn seed_of(byte: u8) -> Seed {
        [byte; 32]
    }

    /// `pruned` gives the four public keys of leanVM's own test `pruned_public_keys_are_pinned`.
    /// So this build of leanVM, on the machine that writes the vectors, is the one that leanVM
    /// tested.
    #[test]
    fn pruned_keys_are_the_ones_of_leanvms_test() {
        let leaves = [7..=7, 0..=2, 1020..=1030, u32::MAX - 2..=u32::MAX];
        let keys = [
            "0x38fb406952fa2455d940d0727ddde3bcbef3b6f5d60a127d710276b6893d9e81bd8e0bc3",
            "0xf5ce96923fef829eb70517bcc4d115311f25e33c16a3d89397e8260294f609ce1fac7562",
            "0x9dc856154ef3b9e617facb0cdf6f3417fdb24ff89e2f937f77e207861a3bb513f2e0a8ae",
            "0xf116a42a6db9608d4eca851e31cd1fcc3a42b808797a84d801f326557a535698bbd5476a",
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
        let message = labeled_message("layout message");
        let signature = secret.sign(&message, 0x0102_0304);
        let bytes = signature.to_bytes();
        assert_eq!(bytes[..4], [0x04, 0x03, 0x02, 0x01]);
        assert_eq!(bytes[RANDOMIZER_AT..VALUES_AT], signature.randomizer);
        assert_eq!(bytes[VALUES_AT..VALUES_AT + N], signature.values[0]);
        assert_eq!(bytes[PATH_AT - N..PATH_AT], signature.values[CHAINS - 1]);
        assert_eq!(bytes[PATH_AT..PATH_AT + N], signature.path[0]);
        assert_eq!(bytes[SIGNATURE_SIZE - N..], signature.path[HEIGHT - 1]);
        assert_eq!((RANDOMIZER_AT, VALUES_AT, PATH_AT), (4, 22, 1318));
        assert_eq!(Signature::from_bytes(&bytes), signature);
        assert_eq!(verify(&secret.public_key(), &message, &bytes), Answer::True);
    }

    /// A field of another length is null, whatever the other fields are.
    #[test]
    fn verify_is_null_for_another_length() {
        let secret = SecretKey::over(&labeled("lengths"), 5..=5);
        let (key, message) = (secret.public_key(), labeled_message("lengths message"));
        let signature = secret.sign(&message, 5).to_bytes();
        assert_eq!(verify(&key, &message, &signature), Answer::True);
        assert_eq!(
            verify(&key[..KEY_SIZE - 1], &message, &signature),
            Answer::Null
        );
        assert_eq!(
            verify(&[&key[..], &[0]].concat(), &message, &signature),
            Answer::Null
        );
        assert_eq!(
            verify(&key, &message[..MESSAGE_SIZE - 1], &signature),
            Answer::Null
        );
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
        let message = labeled_message("one digest message");
        assert_eq!(secret.sign(&message, 9), secret.sign(&message, 9));
        // Another leaf of the key is another one-time key.
        secret.sign(&labeled_message("another message"), 10);
        secret.sign(&labeled_message("another message"), 9);
    }

    /// The hash of each input that is laid out here is the value that leanVM's function gives,
    /// and each input has its parts where the spec has them.
    #[test]
    fn inputs_hash_to_leanvms_values() {
        let drawn = |label: &str| -> Digest { labeled(label)[..N].try_into().unwrap() };
        let (param, root, leaf) = (
            drawn("inputs parameter"),
            drawn("inputs root"),
            0xa5c3_7e19u32,
        );
        let message = labeled_message("inputs message");
        let randomizer = drawn("inputs randomizer");

        let input = inputs::digest(&randomizer, &param, &root, leaf, &message);
        assert_eq!(
            th_of(&input),
            message_digest(&randomizer, &param, &root, leaf, &message)
        );
        assert_eq!(input.len(), 122);
        assert_eq!(input[..18], randomizer);
        assert_eq!(input[18..36], param);
        assert_eq!(input[36..54], root);
        assert_eq!(input[54..56], [0x00, 0x1a]);
        assert_eq!(&input[56..82], b"leanXMSS:n18:h32:w4v72T147");
        assert_eq!(input[82..118], message);
        assert_eq!(input[118..122], [0xa5, 0xc3, 0x7e, 0x19]);

        let value = drawn("inputs value");
        for (i, from) in [(0, 0), (1, 1), (71, 2), (35, 0)] {
            let input = inputs::chain_step(&param, leaf, i, from, &value);
            assert_eq!(
                th_of(&input),
                chain(&param, leaf, i, from, from + 1, value),
                "chain {i} from {from}"
            );
            assert_eq!(input.len(), 58);
            assert_eq!(input[..18], param);
            assert_eq!(input[18..27], [0; 9]);
            assert_eq!(input[27], 0);
            assert_eq!(input[28..32], leaf.to_be_bytes());
            assert_eq!(input[32..36], (i as u32).to_be_bytes());
            assert_eq!(input[36..40], (from as u32).to_be_bytes());
            assert_eq!(input[40..58], value);
        }

        let ends: [Digest; CHAINS] = std::array::from_fn(|i| drawn(&format!("inputs end {i}")));
        let input = inputs::leaf(&param, leaf, &ends);
        assert_eq!(th_of(&input), leaf_hash(&param, leaf, &ends));
        assert_eq!(input.len(), 1336);
        assert_eq!(input[..18], param);
        assert_eq!(input[18..27], [0; 9]);
        assert_eq!(input[27], 1);
        assert_eq!(input[28..32], leaf.to_be_bytes());
        assert_eq!(input[32..40], [0; 8]);
        assert_eq!(input[40..58], ends[0]);
        assert_eq!(input[1336 - N..], ends[CHAINS - 1]);

        let children = [drawn("inputs left"), drawn("inputs right")];
        for level in [1, 16, 17, 31, 32] {
            let index = (u64::from(leaf) >> level) as u32;
            let input = inputs::node(&param, level, index, &children);
            assert_eq!(
                th_of(&input),
                node(&param, level, index, &children),
                "level {level}"
            );
            assert_eq!(input.len(), 76);
            assert_eq!(input[..18], param);
            assert_eq!(input[18..27], [0; 9]);
            assert_eq!(input[27], 2);
            assert_eq!(input[28..32], [0; 4]);
            assert_eq!(input[32..36], (level as u32).to_be_bytes());
            assert_eq!(input[36..40], index.to_be_bytes());
            assert_eq!(input[40..58], children[0]);
            assert_eq!(input[58..76], children[1]);
        }
    }

    /// The lines that stand in for leanVM's signer give what its `sign` gives, under keys that
    /// leanVM builds: each chain value of a signature is the start of its chain walked to its
    /// digit, and its randomizer is the first one from `first_randomizer` on whose digest is a
    /// codeword.
    #[test]
    fn from_seed_is_what_leanvms_signer_derives() {
        for (name, leaves, leaf) in [
            ("one", 7..=7, 7),
            ("range", 0xa5c3_7e00..=0xa5c3_7e40, 0xa5c3_7e19),
            ("last", u32::MAX - 1..=u32::MAX, u32::MAX),
        ] {
            let seed = labeled(&format!("from seed {name}"));
            let secret = SecretKey::over(&seed, leaves.clone());
            let key = secret.public_key();
            let (root, param) = (root_of(&key), param_of(&key));
            let (derived_param, sk_prf) = from_seed::key_values(&seed, &leaves);
            assert_eq!(derived_param, param);
            let message = labeled_message(&format!("from seed {name} message"));
            let signature = secret.sign(&message, leaf);

            let starts = from_seed::chain_starts(&param, &seed, leaf);
            let digest = message_digest(&signature.randomizer, &param, &root, leaf, &message);
            for (i, digit) in digits(&digest).into_iter().enumerate() {
                let value = chain(&param, leaf, i, 0, usize::from(digit), starts[i]);
                assert_eq!(value, signature.values[i], "{name}, chain {i}");
            }

            let first = from_seed::first_randomizer(&sk_prf, &param, leaf, &message);
            let tried = (0u64..1 << 24)
                .find(|&c| be144_add(&first, c) == signature.randomizer)
                .unwrap_or_else(|| panic!("{name}: signature randomizer not within 2^24 of R_0"));
            let codeword = |counter: u64| {
                let randomizer = be144_add(&first, counter);
                let digits = digits(&message_digest(&randomizer, &param, &root, leaf, &message));
                digits.iter().map(|&d| usize::from(d)).sum::<usize>() == TARGET_SUM
            };
            assert!(codeword(tried));
            assert!((0..tried).all(|counter| !codeword(counter)), "{name}");
        }
    }

    /// The parameter of the key of leanVM's test seed over every leaf is the one of leanVM's
    /// test key, which its `known_answer.hex` has.
    #[test]
    fn full_param_is_the_one_of_leanvms_test_key() {
        let seed: Seed = std::array::from_fn(|i| (37 * i + 11) as u8);
        let (param, _) = from_seed::full_param(&seed);
        assert_eq!(hex(&param), "0x2b531ee762d467c83e257a2bb0797524879e");
    }

    /// The batched digests are the ones of `message_digest`, for both parts that a search runs
    /// over, at a leaf whose four index bytes differ.
    #[test]
    fn trials_are_message_digests() {
        let param: PublicParam = labeled("trials parameter")[..N].try_into().unwrap();
        let root: Digest = labeled("trials root")[..N].try_into().unwrap();
        let message = labeled_message("trials message");
        let randomizer: Randomizer = labeled("trials randomizer")[..N].try_into().unwrap();
        let leaf = 0xa5c3_7e19;
        // More values than a batch of any backend, and not a whole number of batches.
        let values: Vec<Digest> = (0..73)
            .map(|i| labeled(&format!("trial {i}"))[..N].try_into().unwrap())
            .collect();
        let mut digests = vec![[0; N]; values.len()];

        Trials::new(
            &param,
            &root,
            leaf,
            &message,
            &randomizer,
            Searched::Randomizer,
        )
        .digests(&values, &mut digests);
        for (value, digest) in values.iter().zip(&digests) {
            let expected = message_digest(value, &param, &root, leaf, &message);
            assert_eq!(*digest, expected);
        }

        Trials::new(
            &param,
            &root,
            leaf,
            &message,
            &randomizer,
            Searched::MessageEnd,
        )
        .digests(&values, &mut digests);
        for (value, digest) in values.iter().zip(&digests) {
            let mut tried = message;
            tried[N..].copy_from_slice(value);
            let expected = message_digest(&randomizer, &param, &root, leaf, &tried);
            assert_eq!(*digest, expected);
        }
    }
}
