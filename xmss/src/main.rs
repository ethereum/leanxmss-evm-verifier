//! Generates the test vectors that need a secret key, using leanVM's implementation of leanXMSS.
//! Run with `--release`.
//!
//!     cargo run --release -- [--chain-id <id>] [--proofs <n>] [--out <path>]
//!
//! Without arguments it writes the proofs of possession of the tests in `contracts/` (committed):
//!   vectors/leanxmss_pop.json
//!
//! A proof signs the chain ID, so tests that run on another chain, such as the execution-specs
//! tests on chain 1, need vectors of their own. `--proofs` sets how many valid proofs they get.
//!
//! With `--reserved` it writes `verify` cases at the reserved leaves and past them to a
//! directory, in leanVM's format:
//!
//!     cargo run --release -- --reserved <directory>
//!
//! With `--every-reserved-leaf` it writes a signature at every reserved leaf of one key to a
//! directory, for `test_EveryReservedLeaf` in `contracts/`. They take about 80 MB and aren't
//! committed. `--key` names another key than the default one. `--part` signs only the `i`-th of
//! `n` parts of the leaves, so that the parts can be signed on different machines:
//!
//!     cargo run --release -- --every-reserved-leaf <directory> [--key <name>] [--part <i>/<n>]
//!
//! `contracts/scripts/every-reserved-leaf.sh` runs it and then the test.
//!
//! With `--check` it writes nothing. It reads directories of `verify` cases, which are in
//! leanVM's format, and files of signatures, as `leanxmss_pop.json` is. It fails unless leanVM's
//! `verify` gives the output of each case and accepts each signature:
//!
//!     cargo run --release -- --check ../vectors/leanvm/xmss/verify

use std::collections::HashMap;
use std::env;
use std::fs;
use std::ops::{Range, RangeInclusive};
use std::path::{Path, PathBuf};
use std::process;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use keccak256::hash;
use lean_xmss::*;

// The generator is being split into modules. The commands move to them in a next commit, and
// until then the tests are what uses them.
#[allow(dead_code)]
mod build;
#[allow(dead_code)]
mod bytes;
#[allow(dead_code)]
mod case;
#[allow(dead_code)]
mod explain;
#[allow(dead_code)]
mod json;
#[allow(dead_code)]
mod leanvm;
#[allow(dead_code)]
mod threads;

const CONTRACT_VECTORS: &str = "../vectors/leanxmss_pop.json";

/// The chain ID the forge tests run on.
const FORGE_CHAIN_ID: u64 = 31337;

/// The number of valid proofs in the committed vectors.
const CONTRACT_PROOFS: usize = 3;

/// Proofs of possession are signed at leaf index 0, which EIP-8450 reserves for them
/// (`PQ_POSSESSION_XMSS_INDEX`).
const POP_LEAF: LeafIndex = 0;

/// The number of reserved leaves of a key, which are its first ones. It is
/// `XMSS_RESERVED_LEAVES` in the consensus specs, where it isn't settled. The verifier of sys-asm
/// only accepts a signature at a reserved leaf.
///
/// Every vector that depends on the number comes from this constant. `leanxmss_pop.json` has
/// it as `reservedLeaves`, and the tests in `contracts/` read it there. After changing it, write
/// the vectors again, as `xmss/README.md` says.
const RESERVED_LEAVES: LeafIndex = 1 << 15;

// The number is a power of two: the cases of `--reserved` are named by the bits of the index of
// a reserved leaf, and the verifier of sys-asm checks the index with a mask. That verifier only
// follows the spec in the first bottom tree, which has 2^16 leaves, so there are no more
// reserved leaves than that. The fixed cases of `contracts/` need a leaf between the first and
// the last.
const _: () = assert!(RESERVED_LEAVES.is_power_of_two());
const _: () = assert!(RESERVED_LEAVES >= 4 && RESERVED_LEAVES <= 1 << 16);

/// How many reserved leaves the cases of `--reserved` draw from a hash under their second key.
const DRAWN_LEAVES: usize = 16;

/// The keys of the cases of `--reserved` after the first two. Each one signs at the first and
/// at the last reserved leaf, at `KEY_DRAWN_LEAVES` drawn ones and at a leaf past them.
const OTHER_KEYS: [char; 6] = ['C', 'D', 'E', 'F', 'G', 'H'];
const KEY_DRAWN_LEAVES: usize = 4;

/// How many signatures a file of `--every-reserved-leaf` has.
const FILE_LEAVES: usize = 256;

/// Test keys are named by letter. Key D signs `noDomain`, the invalid proof whose message lacks
/// the domain, so it can't also sign a valid proof: both would be at leaf 0. The valid proofs use
/// the other letters in order (A, B, C, E, ...), so proof `i` has the same key for any `--proofs`.
const NO_DOMAIN_KEY: char = 'D';

type BlsPubkey = [u8; 48];

fn main() {
    let args = Args::parse();
    if let Some(paths) = &args.check {
        return check(paths);
    }
    if let Some(dir) = &args.reserved {
        return reserved(dir);
    }
    if let Some(dir) = &args.every_reserved_leaf {
        return every_reserved_leaf(dir, args.key.as_deref(), args.part);
    }
    fs::create_dir_all(args.out.parent().unwrap()).unwrap();
    fs::write(&args.out, vectors(args.chain_id, args.proofs)).unwrap();
    println!("wrote {}", args.out.canonicalize().unwrap().display());
}

struct Args {
    chain_id: u64,
    proofs: usize,
    out: PathBuf,
    check: Option<Vec<PathBuf>>,
    reserved: Option<PathBuf>,
    every_reserved_leaf: Option<PathBuf>,
    key: Option<String>,
    part: Option<Part>,
}

/// The `part`-th of `parts` parts of the files of `--every-reserved-leaf`, from 1.
#[derive(Clone, Copy)]
struct Part {
    part: usize,
    parts: usize,
}

impl Part {
    /// The part that `<i>/<n>` names.
    fn parse(text: &str) -> Option<Self> {
        let (part, parts) = text.split_once('/')?;
        let (part, parts) = (part.parse().ok()?, parts.parse().ok()?);
        (1..=parts).contains(&part).then_some(Self { part, parts })
    }

    /// Its files, of `files` in all. The parts are one after another and together have every
    /// file. `test_EveryReservedLeaf` in `contracts/` splits the files the same way.
    fn files(self, files: usize) -> Range<usize> {
        (self.part - 1) * files / self.parts..self.part * files / self.parts
    }
}

impl Args {
    fn parse() -> Self {
        let mut args = Self {
            chain_id: FORGE_CHAIN_ID,
            proofs: CONTRACT_PROOFS,
            out: Path::new(env!("CARGO_MANIFEST_DIR")).join(CONTRACT_VECTORS),
            check: None,
            reserved: None,
            every_reserved_leaf: None,
            key: None,
            part: None,
        };
        let mut words = env::args().skip(1);
        while let Some(flag) = words.next() {
            let Some(value) = words.next() else {
                usage(&format!("{flag} needs a value"))
            };
            match flag.as_str() {
                "--chain-id" => {
                    args.chain_id = value.parse().unwrap_or_else(|_| usage("bad --chain-id"))
                }
                "--proofs" => args.proofs = value.parse().unwrap_or_else(|_| usage("bad --proofs")),
                "--out" => args.out = PathBuf::from(value),
                // Every word after `--check` is a path.
                "--check" => {
                    let rest = words.by_ref().map(PathBuf::from);
                    args.check = Some([PathBuf::from(value)].into_iter().chain(rest).collect())
                }
                "--reserved" => args.reserved = Some(PathBuf::from(value)),
                "--every-reserved-leaf" => args.every_reserved_leaf = Some(PathBuf::from(value)),
                "--key" => args.key = Some(value),
                "--part" => {
                    args.part = Some(Part::parse(&value).unwrap_or_else(|| usage("bad --part")))
                }
                _ => usage(&format!("unknown argument {flag}")),
            }
        }
        if (args.key.is_some() || args.part.is_some()) && args.every_reserved_leaf.is_none() {
            usage("--key and --part go with --every-reserved-leaf");
        }
        let max = proof_letters().count();
        if !(1..=max).contains(&args.proofs) {
            usage(&format!("--proofs must be between 1 and {max}"));
        }
        args
    }
}

fn usage(error: &str) -> ! {
    eprintln!("error: {error}");
    eprintln!("usage: cargo run --release -- [--chain-id <id>] [--proofs <n>] [--out <path>]");
    eprintln!("       cargo run --release -- --reserved <directory to write verify cases to>");
    eprintln!(
        "       cargo run --release -- --every-reserved-leaf <directory> [--key <name>] [--part <i>/<n>]"
    );
    eprintln!(
        "       cargo run --release -- --check <directory of verify cases or .json of signatures>..."
    );
    process::exit(2);
}

/// Checks `verify` cases and signatures against leanVM's `verify`, and exits with an error
/// unless it gives the output of every case and accepts every signature. A path that ends in
/// `.json` is a file of signatures, and any other one is a directory of cases. It prints the
/// cases whose output is another one and the signatures that don't verify.
///
/// The cases that the tests in `contracts/` build have no secret key, and their outputs are what
/// the verifier with loops answers, so this checks them with code that shares none with it.
fn check(paths: &[PathBuf]) {
    let mut wrong = 0;
    for path in paths {
        wrong += match path
            .extension()
            .is_some_and(|extension| extension == "json")
        {
            true => check_signatures(path),
            false => check_cases(path),
        };
    }
    if wrong != 0 {
        fail(&format!(
            "leanVM's verify gives another answer than expected {wrong} times"
        ));
    }
}

fn fail(error: &str) -> ! {
    eprintln!("error: {error}");
    process::exit(1);
}

/// Runs the cases of a directory, and returns how many have another output than leanVM's. A
/// case is a directory with a `data.yaml` in the flat form of leanVM's cases: the public key,
/// the message and the signature in single quotes, and then the output.
fn check_cases(dir: &Path) -> usize {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| usage(&format!("{}: {e}", dir.display())));
    let mut cases: Vec<_> = entries
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir())
        .collect();
    cases.sort();
    if cases.is_empty() {
        fail(&format!("no cases in {}", dir.display()));
    }

    let mut wrong = 0;
    for case in &cases {
        let name = case.file_name().unwrap().to_string_lossy();
        let text = fs::read_to_string(case.join("data.yaml")).unwrap();
        let parts: Vec<_> = text.split('\'').collect();
        let [a, key, b, message, c, signature, output] = parts[..] else {
            panic!("{name}: unexpected data.yaml")
        };
        assert_eq!(
            [a, b, c],
            ["input:\n  public_key: ", "\n  message: ", "\n  signature: "],
            "{name}: unexpected data.yaml"
        );
        let expected = output.trim().strip_prefix("output: ").unwrap();
        let answer = answer(&unhex(key), &unhex(message), &unhex(signature));
        if answer != expected {
            wrong += 1;
            println!("{name}: leanVM says {answer}, the case says {expected}");
        }
    }
    println!("{}: {} cases", dir.display(), cases.len());
    wrong
}

/// Runs the signatures of a file, and returns how many leanVM doesn't accept. Each object of
/// the file that has an `xmssPubkey` has a `message` and a `signature` after it, as `vectors`
/// writes them, and the signature has to verify.
fn check_signatures(file: &Path) -> usize {
    let text =
        fs::read_to_string(file).unwrap_or_else(|e| usage(&format!("{}: {e}", file.display())));
    let objects: Vec<_> = text.split("\"xmssPubkey\": \"").skip(1).collect();
    // An object without one of the three fields would take the field of the next object.
    let count = |name: &str| text.matches(&format!("\"{name}\": \"")).count();
    if objects.is_empty() || [count("message"), count("signature")] != [objects.len(); 2] {
        fail(&format!("{} isn't a file of signatures", file.display()));
    }

    let mut wrong = 0;
    for (index, object) in objects.iter().enumerate() {
        let key = object.split_once('"').unwrap().0;
        let [message, signature] = ["message", "signature"].map(|name| {
            let (_, rest) = object.split_once(&format!("\"{name}\": \"")).unwrap();
            rest.split_once('"').unwrap().0
        });
        let answer = answer(&unhex(key), &unhex(message), &unhex(signature));
        if answer != "true" {
            wrong += 1;
            println!(
                "{}, signature {index}: leanVM says {answer}, and it has to verify",
                file.display()
            );
        }
    }
    println!("{}: {} signatures", file.display(), objects.len());
    wrong
}

/// What leanVM answers for an input, as the output of a case: null for a field of the wrong
/// length, and otherwise what its `verify` returns.
fn answer(key: &[u8], message: &[u8], signature: &[u8]) -> &'static str {
    let (Ok(key), Ok(message), Ok(signature)) = (
        <&[u8; PUB_KEY_SIZE]>::try_from(key),
        <&Message>::try_from(message),
        <&[u8; SIG_SIZE]>::try_from(signature),
    ) else {
        return "null";
    };
    let key = LeanXmssPublicKey::from_bytes(key);
    match verify(&key, message, &LeanXmssSignature::from_bytes(signature)) {
        true => "true",
        false => "false",
    }
}

/// A `verify` case of `--reserved`: its name after `verify_reserved_`, the letter of the seed
/// of the key that signs it, and its leaf index. The key is the one of that seed pruned to the
/// leaf, so two cases of one letter have the same seed and two public keys.
struct ReservedCase {
    name: String,
    key: char,
    leaf: LeafIndex,
}

/// The cases of `--reserved`. Every one is a signature that verifies, so a verifier of the
/// reserved leaves accepts a case when its leaf index is below `RESERVED_LEAVES`. With `b` the
/// number of bits of the index of a reserved leaf, the kinds are:
///
///  - `bit_<k>`: only bit `k` of the leaf index is set, for each of the `b` bits. On the path of
///    the bottom layer, one node is a right child.
///  - `all_but_bit_<k>`: only bit `k` of those `b` is clear, so one node is a left child.
///  - `last`: the last reserved leaf, with the `b` bits set.
///  - `past_bit_<k>`: the leaf index is `2^k`, for each of the bits past those `b`. The leaf
///    isn't reserved, so a verifier of the reserved leaves rejects a signature that verifies.
///  - `drawn_<i>`: reserved leaves drawn from a hash, under the second key.
///  - `key_<letter>_first`, `key_<letter>_last` and `key_<letter>_drawn_<i>`: the first reserved
///    leaf, the last one and drawn ones, under each of `OTHER_KEYS`.
///  - `key_<letter>_past`: a drawn leaf of the `RESERVED_LEAVES` after the reserved ones, under
///    each of `OTHER_KEYS`. Its index has the bit after those `b` set, and other bits.
fn reserved_cases() -> Vec<ReservedCase> {
    let bits = RESERVED_LEAVES.trailing_zeros();
    let last = RESERVED_LEAVES - 1;
    let mut cases = Vec::new();
    let mut case = |name: String, key: char, leaf: LeafIndex| {
        cases.push(ReservedCase { name, key, leaf });
    };

    for k in 0..bits {
        case(format!("bit_{k}"), 'A', 1 << k);
    }
    for k in 0..bits {
        case(format!("all_but_bit_{k}"), 'A', last ^ (1 << k));
    }
    case("last".to_string(), 'A', last);
    let leaves = drawn("leanxmss-evm-verifier reserved leaf", DRAWN_LEAVES, &[]);
    for (i, leaf) in leaves.into_iter().enumerate() {
        case(format!("drawn_{i}"), 'B', leaf);
    }
    for k in bits..LeafIndex::BITS {
        case(format!("past_bit_{k}"), 'A', 1 << k);
    }
    for key in OTHER_KEYS {
        let letter = key.to_ascii_lowercase();
        case(format!("key_{letter}_first"), key, 0);
        case(format!("key_{letter}_last"), key, last);
        let label = format!("leanxmss-evm-verifier reserved leaf of key {key}");
        for (i, leaf) in drawn(&label, KEY_DRAWN_LEAVES, &[0, last])
            .into_iter()
            .enumerate()
        {
            case(format!("key_{letter}_drawn_{i}"), key, leaf);
        }
        let label = format!("leanxmss-evm-verifier leaf past the reserved ones of key {key}");
        case(
            format!("key_{letter}_past"),
            key,
            RESERVED_LEAVES + drawn(&label, 1, &[])[0],
        );
    }
    cases
}

/// `count` reserved leaves drawn from the hashes of `label` and a counter, each one once and
/// none of `taken`.
fn drawn(label: &str, count: usize, taken: &[LeafIndex]) -> Vec<LeafIndex> {
    let mut leaves: Vec<LeafIndex> = Vec::new();
    for counter in 0u32.. {
        if leaves.len() == count {
            break;
        }
        let digest = hash(format!("{label} {counter}").as_bytes());
        let leaf = u32::from_le_bytes(digest[..4].try_into().unwrap()) % RESERVED_LEAVES;
        if !leaves.contains(&leaf) && !taken.contains(&leaf) {
            leaves.push(leaf);
        }
    }
    leaves
}

/// Writes the cases of `reserved_cases` to `dir`: a directory per case, named `verify_reserved_`
/// and the name of the case, with a `data.yaml` in the flat form of leanVM's cases. It replaces
/// the cases that `dir` has.
fn reserved(dir: &Path) {
    let cases = reserved_cases();

    // A leaf signs one message, and each case has its own.
    let mut used = HashMap::new();
    for case in &cases {
        if let Some(other) = used.insert((case.key, case.leaf), &case.name) {
            panic!(
                "{} and {other} are at the same leaf of key {}",
                case.name, case.key
            );
        }
    }

    // A case past the reserved leaves is at a leaf up to 2^31, and a key over that many leaves
    // hashes every one-time key below it. So each case has a key of its own.
    let signed = parallel(&cases, |case| {
        let seed =
            hash(format!("leanxmss-evm-verifier reserved leaves key {}", case.key).as_bytes());
        let (sk, pk) = key_over(&seed, case.leaf..=case.leaf);
        let name = format!("verify_reserved_{}", case.name);
        let message = hash(format!("leanxmss-evm-verifier {name}").as_bytes());
        let signature = sign(&sk, &message, case.leaf);
        assert!(verify(&pk, &message, &signature), "the signature verifies");
        (name, pk.to_bytes(), message, signature.to_bytes())
    });

    fs::create_dir_all(dir).unwrap();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if path.is_dir() && name.starts_with("verify_reserved_") {
            fs::remove_dir_all(path).unwrap();
        }
    }
    for (name, key, message, signature) in &signed {
        let case = dir.join(name);
        fs::create_dir(&case).unwrap();
        let text = format!(
            "input:\n  public_key: {}\n  message: {}\n  signature: {}\noutput: true\n",
            quoted(key),
            quoted(message),
            quoted(signature)
        );
        fs::write(case.join("data.yaml"), text).unwrap();
    }
    let reserved = cases
        .iter()
        .filter(|case| case.leaf < RESERVED_LEAVES)
        .count();
    println!(
        "wrote {} cases to {}: {reserved} at a reserved leaf and {} past them",
        cases.len(),
        dir.display(),
        cases.len() - reserved
    );
}

/// Writes a signature at every reserved leaf of one key to `dir`, in files of `FILE_LEAVES`
/// signatures named `0.bin`, `1.bin` and so on, in the order of the leaves. A file is the
/// calldata of sys-asm's test wrapper for each of its signatures, one after another:
/// `key (32) ‖ message (32) ‖ signature (1556)`. Each leaf signs a message of its own.
///
/// The key comes from a public seed, and it is pruned to the reserved leaves. `name` gives
/// another key than the default one, with the same messages.
///
/// With `part` it only writes the files of that part, which have the names and the signatures
/// that they have without it.
fn every_reserved_leaf(dir: &Path, name: Option<&str>, part: Option<Part>) {
    let leaves: Vec<LeafIndex> = (0..RESERVED_LEAVES).collect();
    let files: Vec<&[LeafIndex]> = leaves.chunks(FILE_LEAVES).collect();
    let part = part.unwrap_or(Part { part: 1, parts: 1 });
    if part.parts > files.len() {
        usage(&format!(
            "--part has more parts than the {} files",
            files.len()
        ));
    }
    let written = part.files(files.len());

    let mut label = "leanxmss-evm-verifier key of every reserved leaf".to_string();
    if let Some(name) = name {
        label = format!("{label} {name}");
    }
    let (sk, pk) = key_over(&hash(label.as_bytes()), 0..=RESERVED_LEAVES - 1);

    fs::create_dir_all(dir).unwrap();
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "bin") {
            fs::remove_file(path).unwrap();
        }
    }
    for file in written.clone() {
        let inputs = parallel(files[file], |&leaf| {
            let message =
                hash(format!("leanxmss-evm-verifier every reserved leaf {leaf}").as_bytes());
            let signature = sign(&sk, &message, leaf);
            assert!(verify(&pk, &message, &signature), "the signature verifies");
            [&pk.to_bytes()[..], &message, &signature.to_bytes()].concat()
        });
        fs::write(dir.join(format!("{file}.bin")), inputs.concat()).unwrap();
    }
    println!(
        "wrote the signatures at the reserved leaves {} to {} of the key {} to {}",
        files[written.start][0],
        files[written.end - 1].last().unwrap(),
        quoted(&pk.to_bytes()),
        dir.display()
    );
}

/// The key of `seed` over `leaves`, with its public key. leanVM's `key_gen` builds the key of
/// the spec, over the 2^32 leaves, which hashes every one-time key. So the keys here are pruned
/// to the leaves they sign at. The public key of a pruned key depends on its range, and it isn't
/// the one that the spec gives for the seed.
fn key_over(
    seed: &SecretKey,
    leaves: RangeInclusive<LeafIndex>,
) -> (LeanXmssExpandedSecretKey, LeanXmssPublicKey) {
    let sk = LeanXmssExpandedSecretKey::pruned(seed, leaves).expect("a range with a leaf");
    let pk = sk.public_key();
    (sk, pk)
}

/// `f` of each item, in the order of the items, computed on every core.
fn parallel<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let results: Vec<Mutex<Option<R>>> = items.iter().map(|_| Mutex::new(None)).collect();
    thread::scope(|s| {
        for _ in 0..thread::available_parallelism().map_or(1, |n| n.get()) {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(i) else { break };
                    *results[i].lock().unwrap() = Some(f(item));
                }
            });
        }
    });
    results
        .into_iter()
        .map(|result| result.into_inner().unwrap().unwrap())
        .collect()
}

/// The bytes as a `0x` hex string in single quotes, as a `data.yaml` has them.
fn quoted(bytes: &[u8]) -> String {
    let digits: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    format!("'0x{digits}'")
}

/// The bytes of a `0x` hex string.
fn unhex(text: &str) -> Vec<u8> {
    let digits = text.strip_prefix("0x").expect("a 0x prefix");
    (0..digits.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&digits[i..i + 2], 16).expect("hex digits"))
        .collect()
}

/// The letters of the keys that sign valid proofs, in order.
fn proof_letters() -> impl Iterator<Item = char> {
    ('A'..='Z').filter(|&letter| letter != NO_DOMAIN_KEY)
}

/// A key's seed, from its letter: these keys are public. Leaf 0 of a key signs for one chain only,
/// so the keys of any chain but forge's have the chain ID in their label.
fn seed(chain_id: u64, letter: char) -> SecretKey {
    let label = match chain_id {
        FORGE_CHAIN_ID => format!("test key {letter}"),
        _ => format!("test key {letter} for chain {chain_id}"),
    };
    hash(format!("leanxmss-evm-verifier {label}").as_bytes())
}

fn pop_domain() -> [u8; 32] {
    hash(b"leanXMSS registration proof of possession v1")
}

/// The message a proof of possession signs, which binds the XMSS key to one BLS key on one chain.
fn pop_message(chain_id: u64, bls_pubkey: &BlsPubkey, xmss_pubkey: &[u8; PUB_KEY_SIZE]) -> Message {
    hash(&[&pop_domain()[..], &word(chain_id), bls_pubkey, xmss_pubkey].concat())
}

/// 48 bytes derived from a label, standing in for a BLS public key. The registration contracts
/// of sys-asm don't check that it's a valid one.
fn bls_pubkey(label: &str) -> BlsPubkey {
    let high = hash(format!("leanxmss-evm-verifier BLS key {label}").as_bytes());
    let mut pubkey = [0; 48];
    pubkey[..32].copy_from_slice(&high);
    pubkey[32..].copy_from_slice(&hash(&high)[..16]);
    pubkey
}

/// The BLS key that the key with this letter registers, labeled with the letter's index: key A
/// registers `bls_pubkey("0")`.
fn bls_pubkey_of(letter: char) -> BlsPubkey {
    bls_pubkey(&(letter as u32 - 'A' as u32).to_string())
}

/// `value` as a 32-byte big-endian word.
fn word(value: u64) -> [u8; 32] {
    let mut out = [0; 32];
    out[24..].copy_from_slice(&value.to_be_bytes());
    out
}

/// Signs with one key for one chain, and refuses to sign two different messages at one leaf index.
struct Signer {
    chain_id: u64,
    sk: LeanXmssExpandedSecretKey,
    pubkey: [u8; PUB_KEY_SIZE],
    used: HashMap<LeafIndex, Message>,
}

impl Signer {
    /// The key with this letter, pruned to the leaves from 0 to `last`.
    fn new(chain_id: u64, letter: char, last: LeafIndex) -> Self {
        let (sk, pk) = key_over(&seed(chain_id, letter), 0..=last);
        Self {
            chain_id,
            sk,
            pubkey: pk.to_bytes(),
            used: HashMap::new(),
        }
    }

    fn sign(&mut self, leaf_index: LeafIndex, message: &Message) -> [u8; SIG_SIZE] {
        let signed = self.used.entry(leaf_index).or_insert(*message);
        assert_eq!(
            signed, message,
            "leaf index {leaf_index:#x} already signed another message"
        );
        let signature = sign(&self.sk, message, leaf_index);
        let key = LeanXmssPublicKey::from_bytes(&self.pubkey);
        assert!(verify(&key, message, &signature), "the signature verifies");
        signature.to_bytes()
    }

    /// This key's proof of possession for `bls_pubkey`.
    fn proof(&mut self, bls_pubkey: &BlsPubkey) -> Proof {
        let message = pop_message(self.chain_id, bls_pubkey, &self.pubkey);
        self.proof_of(bls_pubkey, message, POP_LEAF)
    }

    /// Signs `message` at `leaf_index`, and returns it with the keys it's meant to bind.
    fn proof_of(
        &mut self,
        bls_pubkey: &BlsPubkey,
        message: Message,
        leaf_index: LeafIndex,
    ) -> Proof {
        Proof {
            bls_pubkey: *bls_pubkey,
            xmss_pubkey: self.pubkey,
            message,
            leaf_index,
            signature: self.sign(leaf_index, &message),
        }
    }
}

struct Proof {
    bls_pubkey: BlsPubkey,
    xmss_pubkey: [u8; PUB_KEY_SIZE],
    message: Message,
    leaf_index: LeafIndex,
    signature: [u8; SIG_SIZE],
}

impl Proof {
    fn json(&self, indent: &str) -> String {
        object(
            indent,
            &[
                ("blsPubkey", hex(&self.bls_pubkey)),
                ("xmssPubkey", hex(&self.xmss_pubkey)),
                ("message", hex(&self.message)),
                ("leafIndex", self.leaf_index.to_string()),
                ("signature", hex(&self.signature)),
            ],
        )
    }
}

/// `count` proofs of possession for `chain_id`, and more signatures that the registration
/// contracts of sys-asm must reject. Those contracts accept a proof only at leaf 0, and the
/// verifier they include accepts a signature at any reserved leaf. So the first proof's message
/// is signed at other reserved leaves, where the verifier accepts and a contract has to reject
/// with its own check of the leaf, and at a leaf that isn't reserved, where the verifier rejects
/// too. The last one is a signature of another message at leaf 0.
///
/// With the defaults they are the vectors that `contracts/test/ProofOfPossession.t.sol` checks,
/// and sys-asm copies them for the tests of its registration contracts. They don't depend on the
/// role: a proof that registers an XMSS key for a BLS key works in both the validator and the
/// builder contract.
fn vectors(chain_id: u64, count: usize) -> String {
    let letters: Vec<_> = proof_letters().take(count).collect();
    let (mut keys, mut no_domain_key) = thread::scope(|s| {
        let keys: Vec<_> = letters
            .iter()
            .enumerate()
            .map(|(i, &letter)| {
                // The first key also signs at other leaves, up to the first that isn't reserved.
                let last = if i == 0 { RESERVED_LEAVES } else { POP_LEAF };
                s.spawn(move || Signer::new(chain_id, letter, last))
            })
            .collect();
        let no_domain_key = s.spawn(|| Signer::new(chain_id, NO_DOMAIN_KEY, POP_LEAF));
        (
            keys.into_iter()
                .map(|key| key.join().unwrap())
                .collect::<Vec<_>>(),
            no_domain_key.join().unwrap(),
        )
    });

    let proofs: Vec<_> = letters
        .iter()
        .zip(&mut keys)
        .map(|(&letter, key)| key.proof(&bls_pubkey_of(letter)))
        .collect();

    // The first proof's message signed by its key at three other leaves: the second reserved
    // leaf, the last one, and the first leaf that isn't reserved. The three signatures are
    // valid. The verifier of sys-asm accepts the first two, which are at a reserved leaf, and
    // its registration contracts reject the three, since none is at leaf 0.
    let mut first_at = |leaf| keys[0].proof_of(&proofs[0].bls_pubkey, proofs[0].message, leaf);
    let leaf_one = first_at(POP_LEAF + 1);
    let last_reserved_leaf = first_at(RESERVED_LEAVES - 1);
    let not_reserved_leaf = first_at(RESERVED_LEAVES);

    // And at every reserved leaf whose index has one bit set, leaf `2^k` at position `k`. The
    // verifier accepts each one, so a contract whose check of the leaf left out bit `k` of the
    // index would accept the signature at position `k`. The bits of a leaf that isn't reserved
    // need no signature, since the verifier rejects there.
    let leaf_powers_of_two: Vec<_> = (0..RESERVED_LEAVES.trailing_zeros())
        .map(|k| first_at(1 << k).json("    "))
        .collect();

    // A signature at leaf 0 of the message without the domain, which isn't a proof of possession
    // either.
    let bls = bls_pubkey_of(NO_DOMAIN_KEY);
    let message = hash(&[&word(chain_id)[..], &bls, &no_domain_key.pubkey].concat());
    let no_domain = no_domain_key.proof_of(&bls, message, POP_LEAF);

    let proofs: Vec<_> = proofs.iter().map(|p| p.json("    ")).collect();
    object(
        "",
        &[
            ("chainId", chain_id.to_string()),
            ("popDomain", hex(&pop_domain())),
            ("reservedLeaves", RESERVED_LEAVES.to_string()),
            ("proofs", format!("[\n    {}\n  ]", proofs.join(",\n    "))),
            ("leafOne", leaf_one.json("  ")),
            ("lastReservedLeaf", last_reserved_leaf.json("  ")),
            (
                "leafPowersOfTwo",
                format!("[\n    {}\n  ]", leaf_powers_of_two.join(",\n    ")),
            ),
            ("notReservedLeaf", not_reserved_leaf.json("  ")),
            ("noDomain", no_domain.json("  ")),
        ],
    ) + "\n"
}

/// A JSON object of the given fields, each value already JSON, closed at `indent`.
fn object(indent: &str, fields: &[(&str, String)]) -> String {
    let fields: Vec<_> = fields
        .iter()
        .map(|(name, value)| format!("{indent}  \"{name}\": {value}"))
        .collect();
    format!("{{\n{}\n{indent}}}", fields.join(",\n"))
}

/// A JSON string of the bytes in hex.
fn hex(bytes: &[u8]) -> String {
    let digits: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    format!("\"0x{digits}\"")
}
