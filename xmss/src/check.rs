//! leanVM's `verify` on committed files: the cases of a `cases.json`, the cases of a directory,
//! and the signatures of a file like `leanxmss_pop.json`.
//!
//! `vectors --check` says that the files are the ones that the generator writes. This reads them
//! as another reader would, and runs leanVM on what it finds. For a file of proofs of possession
//! it also computes again, from the bytes of each entry, what the entry is there to show.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use crate::case::{Input, Openings, opened_by_leanvm};
use crate::explain::{Check, Explained, explain};
use crate::fixtures;
use crate::json::Json;
use crate::leanvm::{self, Answer, HEIGHT, Key, LeafIndex, Message, N, RANDOMIZER_AT, TARGET_SUM};
use crate::pop::{self, BlsPubkey, ChainId, PqData};

/// Checks each path, and returns how many answers are other than expected. It prints each one.
/// It is an error when a path isn't what it should be: a list or a directory with no case, a
/// case in another form, a file of signatures with none.
///
/// A path that ends in `.json` is a list of cases if it has `cases`, and otherwise a file of
/// signatures. Any other path is a directory with a directory per case.
pub fn check(paths: &[PathBuf]) -> Result<usize, String> {
    let mut wrong = 0;
    for path in paths {
        let named = |error: String| format!("{}: {error}", path.display());
        wrong += match path
            .extension()
            .is_some_and(|extension| extension == "json")
        {
            false => check_directory(path).map_err(named)?,
            true => {
                let text = fs::read_to_string(path).map_err(|e| named(e.to_string()))?;
                let json = Json::parse(&text).map_err(named)?;
                match json.get("cases") {
                    Some(cases) => check_list(path, cases).map_err(named)?,
                    None => check_signatures(path, &json).map_err(named)?,
                }
            }
        };
    }
    Ok(wrong)
}

/// The input and the output of the case in the directory `dir`.
fn read_case(dir: &Path) -> Result<(Input, Answer), String> {
    let file = dir.join("data.yaml");
    let text = fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    Input::parse_data_yaml(&text).map_err(|e| format!("{}: {e}", file.display()))
}

/// Runs the cases of a directory, which has a directory per case.
fn check_directory(dir: &Path) -> Result<usize, String> {
    let mut cases: Vec<_> = fs::read_dir(dir)
        .map_err(|e| e.to_string())?
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir())
        .collect();
    cases.sort();
    if cases.is_empty() {
        return Err("no cases".to_string());
    }

    let mut wrong = 0;
    for case in &cases {
        let (input, output) = read_case(case)?;
        let answer = input.verify();
        if answer != output {
            wrong += 1;
            println!(
                "{}: leanVM says {}, the case says {}",
                case.display(),
                answer.as_str(),
                output.as_str()
            );
        }
    }
    println!("{}: {} cases", dir.display(), cases.len());
    Ok(wrong)
}

/// Runs the cases of a `cases.json`, whose paths are from its directory. For each case, leanVM's
/// answer has to be the output of its `data.yaml` and of its entry, and the entry has to say
/// what `explain` finds: the leaf and the checks that fail. The list has to have every case
/// that is in a directory under it, and no one-time key may sign two digests over its cases.
fn check_list(file: &Path, cases: &Json) -> Result<usize, String> {
    let root = file.parent().unwrap();
    let entries = cases.as_array().ok_or("cases isn't a list")?;
    if entries.is_empty() {
        return Err("no cases".to_string());
    }

    let mut wrong = 0;
    let mut listed = BTreeSet::new();
    let mut openings = Openings::default();
    for entry in entries {
        let text = |name: &str| {
            let value = entry.get(name).and_then(Json::as_str);
            value.ok_or(format!("an entry without {name}"))
        };
        let path = text("path")?;
        if !listed.insert(path.to_string()) {
            return Err(format!("{path} is there twice"));
        }
        let (input, output) = read_case(&root.join(path))?;
        let mut differ = |what: &str| {
            wrong += 1;
            println!("{path}: {what}");
        };

        let answer = input.verify();
        if answer != output {
            differ(&format!(
                "leanVM says {}, the case says {}",
                answer.as_str(),
                output.as_str()
            ));
        }
        let explained = input.explain();
        let said = match answer {
            Answer::True => Json::Bool(true),
            Answer::False => Json::Bool(false),
            Answer::Null => Json::Null,
        };
        if entry.get("output") != Some(&said) {
            differ(&format!(
                "leanVM says {}, and its entry has another output",
                answer.as_str()
            ));
        }
        let leaf = explained
            .leaf
            .map_or(Json::Null, |leaf| Json::Number(leaf.into()));
        if entry.get("leaf") != Some(&leaf) {
            differ("its entry has another leaf than its signature");
        }
        let fails: Vec<_> = explained
            .fails
            .iter()
            .map(|check| Json::string(check.as_str()))
            .collect();
        if entry.get("fails") != Some(&Json::Array(fails)) {
            differ("its entry has other failing checks than the ones it fails");
        }
        if !opened_by_leanvm(text("suite")?, text("family")?)
            && let Err(error) = openings.record(path, &input)
        {
            differ(&error);
        }
    }

    // Every case under the directory of the list is in the list.
    let mut found = BTreeSet::new();
    find_cases(root, "", &mut found);
    for path in found.difference(&listed) {
        wrong += 1;
        println!("{path}: the case isn't in {}", file.display());
    }
    println!("{}: {} cases", file.display(), entries.len());
    Ok(wrong)
}

/// The directories under `root` that have a `data.yaml`, by their path from it.
fn find_cases(root: &Path, path: &str, found: &mut BTreeSet<String>) {
    let dir = root.join(path);
    if dir.join("data.yaml").is_file() {
        found.insert(path.to_string());
    }
    let Ok(entries) = fs::read_dir(&dir) else {
        return;
    };
    for entry in entries {
        let entry = entry.unwrap();
        if entry.path().is_dir() {
            let name = entry.file_name().to_string_lossy().into_owned();
            let below = if path.is_empty() {
                name
            } else {
                format!("{path}/{name}")
            };
            find_cases(root, &below, found);
        }
    }
}

/// The key, the message and the signature of every object of a file that has a `signature`, at
/// any depth, in the order of the file.
pub fn signatures(json: &Json) -> Result<Vec<Input>, String> {
    let mut objects = Vec::new();
    json.walk(&mut |value| {
        if value.get("signature").is_some() {
            objects.push(value);
        }
    });
    let mut inputs = Vec::new();
    for (index, object) in objects.iter().enumerate() {
        let bytes = |name: &str| {
            let value = object.get(name).and_then(Json::as_bytes);
            value.ok_or(format!("signature {index} has no {name} in hex"))
        };
        inputs.push(Input::new(
            &bytes("xmssPubkey")?,
            &bytes("message")?,
            &bytes("signature")?,
        ));
    }
    Ok(inputs)
}

/// Runs the signatures of a file. Every object that has a `signature`, at any depth, has an
/// `xmssPubkey`, a `message` and `verifies`, and leanVM's answer has to be the one that
/// `verifies` says. A file of proofs of possession also has to have what each of its fields
/// names.
fn check_signatures(file: &Path, json: &Json) -> Result<usize, String> {
    let inputs = signatures(json)?;
    if inputs.is_empty() {
        return Err("no signatures".to_string());
    }
    let mut said = Vec::new();
    json.walk(&mut |value| {
        if value.get("signature").is_some() {
            said.push(value.get("verifies").and_then(Json::as_bool));
        }
    });

    let mut wrong = 0;
    for (index, (input, verifies)) in inputs.iter().zip(said).enumerate() {
        let verifies =
            verifies.ok_or(format!("signature {index} doesn't say whether it verifies"))?;
        let answer = input.verify();
        if (answer == Answer::True) != verifies {
            wrong += 1;
            println!(
                "{}, signature {index}: leanVM says {}, and the file says that it {}",
                file.display(),
                answer.as_str(),
                if verifies {
                    "verifies"
                } else {
                    "doesn't verify"
                }
            );
        }
    }
    if wrong == 0 && json.get("popDomain").is_some() {
        proofs(json)?;
    }
    println!("{}: {} signatures", file.display(), inputs.len());
    Ok(wrong)
}

/// An object of a file of proofs of possession: a request to a registration contract.
struct Proof<'a> {
    /// Where the object is in the file, for an error.
    at: String,
    json: &'a Json,
    bls_pubkey: BlsPubkey,
    xmss_pubkey: Key,
    pq_data: PqData,
    message: Message,
    signature: Vec<u8>,
    verifies: bool,
    registers: bool,
}

impl<'a> Proof<'a> {
    fn read(at: String, json: &'a Json) -> Result<Self, String> {
        fn sized<const SIZE: usize>(
            at: &str,
            json: &Json,
            name: &str,
        ) -> Result<[u8; SIZE], String> {
            let bytes = json.get(name).and_then(Json::as_bytes);
            let bytes = bytes.ok_or(format!("{at} has no {name} in hex"))?;
            let sized = <[u8; SIZE]>::try_from(bytes);
            sized.map_err(|_| format!("the {name} of {at} isn't {SIZE} bytes"))
        }
        let flag = |name: &str| {
            let value = json.get(name).and_then(Json::as_bool);
            value.ok_or(format!("{at} doesn't say whether it {name}"))
        };
        let signature = json.get("signature").and_then(Json::as_bytes);
        let signature = signature.ok_or(format!("{at} has no signature in hex"))?;
        let proof = Self {
            bls_pubkey: sized(&at, json, "blsPubkey")?,
            xmss_pubkey: sized(&at, json, "xmssPubkey")?,
            pq_data: sized(&at, json, "pqData")?,
            message: sized(&at, json, "message")?,
            signature,
            verifies: flag("verifies")?,
            registers: flag("registers")?,
            json,
            at,
        };
        // The index is the one that the signature starts with, which is little-endian.
        let index = proof
            .signature
            .first_chunk()
            .map(|index| u32::from_le_bytes(*index));
        if proof.json.get("leafIndex") != index.map(|index| Json::Number(index.into())).as_ref() {
            return proof.fail("has another leafIndex than its signature starts with");
        }
        Ok(proof)
    }

    fn fail<T>(&self, what: &str) -> Result<T, String> {
        Err(format!("{} {what}", self.at))
    }

    fn name(&self) -> Result<&'a str, String> {
        let name = self.json.get("name").and_then(Json::as_str);
        name.ok_or(format!("{} has no name", self.at))
    }

    fn leaf(&self) -> Option<LeafIndex> {
        self.signature
            .first_chunk()
            .map(|index| u32::from_le_bytes(*index))
    }

    fn explain(&self) -> Explained {
        explain(&self.xmss_pubkey, &self.message, &self.signature)
    }

    /// What holds for every object: `verifies` is leanVM's answer, and `registers` says whether
    /// a contract on `chain_id` has to accept the request. A contract accepts a signature at
    /// leaf 0 that verifies for the message of the request's two keys on its chain.
    fn common(&self, chain_id: &ChainId) -> Result<(), String> {
        let answer = leanvm::verify(&self.xmss_pubkey, &self.message, &self.signature);
        if self.verifies != (answer == Answer::True) {
            return self.fail("has another verifies than leanVM's answer");
        }
        let registers =
            self.verifies && self.leaf() == Some(pop::LEAF) && self.signs_message_of(chain_id);
        if self.registers != registers {
            return self.fail("has another registers than what a contract does");
        }
        Ok(())
    }

    /// Whether the message of the object is `M` for its two keys on `chain_id`.
    fn signs_message_of(&self, chain_id: &ChainId) -> bool {
        self.message == pop::message(chain_id, &self.bls_pubkey, &self.xmss_pubkey)
    }

    /// Fails unless the request is right in everything but its leaf, which is `leaf`.
    fn right_but_for_its_leaf(&self, chain_id: &ChainId, leaf: LeafIndex) -> Result<(), String> {
        if self.leaf() != Some(leaf) {
            return self.fail(&format!("isn't at leaf {leaf:#010x}"));
        }
        if !self.verifies || !self.signs_message_of(chain_id) {
            return self.fail("isn't a signature of the message of its keys");
        }
        Ok(())
    }
}

/// Checks a file of proofs of possession: each entry is the request that its field and its name
/// say, computed again from its bytes.
///
/// `verifies` alone doesn't say that. Junk has `verifies` false too, and a contract rejects it
/// with or without the check that an entry is there for. So an entry that has to fail one check
/// is shown to pass the others: the message is the one of its keys, the leaf is 0, the digits
/// sum to what the name says, the chains reach the root or miss it in the half that the name
/// says.
pub fn proofs(file: &Json) -> Result<(), String> {
    let Json::Object(fields) = file else {
        return Err("the file isn't an object".to_string());
    };
    const GROUPS: [&str; 9] = [
        "proofs",
        "zeroLastSibling",
        "leafPowersOfTwo",
        "leafSeveralBits",
        "wrongMessage",
        "notCodeword",
        "wrongRoot",
        "twoLayer",
        "otherChain",
    ];
    for (name, _) in fields {
        let known = ["chainId", "popDomain", "leftOut"].contains(&name.as_str());
        if !known && !GROUPS.contains(&name.as_str()) {
            return Err(format!("{name} isn't a field of a file of proofs"));
        }
    }
    let chain_id = file.get("chainId").and_then(Json::as_str);
    let chain_id = ChainId::parse(chain_id.ok_or("chainId isn't a string")?)?;
    if file.get("chainId") != Some(&Json::string(&chain_id.to_hex())) {
        return Err("chainId isn't a number in hex with no zeros before it".to_string());
    }
    if file.get("popDomain") != Some(&Json::hex(&pop::domain())) {
        return Err("popDomain isn't the hash of the name of the message".to_string());
    }
    let left_out: Vec<&str> = match file.get("leftOut").and_then(Json::as_array) {
        Some(names) => names.iter().filter_map(Json::as_str).collect(),
        None => return Err("leftOut isn't a list".to_string()),
    };

    // The objects of a field that is a list, and the object of a field that is one.
    let list = |name: &str| -> Result<Vec<Proof>, String> {
        let entries = file.get(name).and_then(Json::as_array);
        let entries = entries.ok_or(format!("{name} isn't a list"))?;
        let read = |(i, entry)| Proof::read(format!("{name}[{i}]"), entry);
        entries.iter().enumerate().map(read).collect()
    };
    let one = |name: &str| match file.get(name) {
        Some(entry) => Proof::read(name.to_string(), entry).map(Some),
        None => Ok(None),
    };
    // Fails unless what a group has and what `leftOut` has of it are `expected`, in order.
    let all_there = |group: &str, there: Vec<String>, expected: Vec<String>| {
        let mut found = Vec::new();
        for name in &expected {
            let left = left_out.contains(&format!("{group}.{name}").as_str());
            match (there.contains(name), left) {
                (true, false) => found.push(name.clone()),
                (false, true) => {}
                (true, true) => return Err(format!("{group} has {name}, which leftOut names")),
                (false, false) => return Err(format!("{group} has no {name}")),
            }
        }
        match there == found {
            true => Ok(()),
            false => Err(format!("{group} has {there:?} in place of {found:?}")),
        }
    };

    let registering = list("proofs")?;
    let Some(first) = registering.first() else {
        return Err("no proofs".to_string());
    };
    if first
        .signature
        .get(RANDOMIZER_AT)
        .is_none_or(|byte| byte & 0x80 == 0)
    {
        return first.fail("doesn't have the high bit of its randomizer's first byte set");
    }
    for proof in &registering {
        proof.common(&chain_id)?;
        if !proof.registers {
            return proof.fail("doesn't register");
        }
    }

    let Some(zero_end) = one("zeroLastSibling")? else {
        return Err("no zeroLastSibling".to_string());
    };
    zero_end.common(&chain_id)?;
    if !zero_end.registers || !zero_end.signature.ends_with(&[0; N]) {
        return zero_end.fail("isn't a proof that registers and ends with 16 zero bytes");
    }

    let powers = list("leafPowersOfTwo")?;
    if powers.len() != HEIGHT {
        return Err("leafPowersOfTwo doesn't have an entry for each of the 32 bits".to_string());
    }
    for (bit, proof) in powers.iter().enumerate() {
        proof.common(&chain_id)?;
        proof.right_but_for_its_leaf(&chain_id, 1 << bit)?;
    }
    let several = list("leafSeveralBits")?;
    if several.len() != pop::SEVERAL_BITS.len() {
        return Err("leafSeveralBits doesn't have its 3 entries".to_string());
    }
    for (proof, leaf) in several.iter().zip(pop::SEVERAL_BITS) {
        proof.common(&chain_id)?;
        proof.right_but_for_its_leaf(&chain_id, leaf)?;
    }

    // A wrong message is left out on a chain where it is the right one. The name says how it
    // is computed, so the chain says which ones those are.
    let wrong = list("wrongMessage")?;
    let mut names = Vec::new();
    for proof in &wrong {
        proof.common(&chain_id)?;
        let name = proof.name()?;
        names.push(name.to_string());
        let computed = pop::wrong_message(
            name,
            &chain_id,
            &proof.bls_pubkey,
            &proof.xmss_pubkey,
            &proof.pq_data,
        );
        if computed != Some(proof.message) {
            return proof.fail(&format!("doesn't have the message that {name} computes"));
        }
        if proof.signs_message_of(&chain_id) {
            return proof.fail("has the right message");
        }
        if !proof.verifies || proof.leaf() != Some(pop::LEAF) {
            return proof.fail("isn't a signature of its message at leaf 0");
        }
        let right = pop::message(&chain_id, &proof.bls_pubkey, &proof.xmss_pubkey);
        if leanvm::verify(&proof.xmss_pubkey, &right, &proof.signature) == Answer::True {
            return proof.fail("verifies for the right message too");
        }
    }
    let word = chain_id.word();
    for name in pop::WRONG_MESSAGES {
        let right_here = match name {
            "zeroChainId" => word == [0; 32],
            "chainIdLittleEndian" => word.iter().eq(word.iter().rev()),
            _ => false,
        };
        if right_here != left_out.contains(&format!("wrongMessage.{name}").as_str()) {
            return Err(format!(
                "wrongMessage.{name} is left out, or isn't, against what the chain ID says"
            ));
        }
    }
    all_there(
        "wrongMessage",
        names,
        pop::WRONG_MESSAGES.map(str::to_string).to_vec(),
    )?;

    // The right message at leaf 0, a digest that isn't a codeword, and the root of the key.
    let not_codeword = list("notCodeword")?;
    let sums = [("sum132", TARGET_SUM - 1), ("sum134", TARGET_SUM + 1)];
    if not_codeword.len() != sums.len() {
        return Err("notCodeword doesn't have its 2 entries".to_string());
    }
    for (proof, (name, sum)) in not_codeword.iter().zip(sums) {
        proof.common(&chain_id)?;
        let explained = proof.explain();
        let found = explained.trace.as_ref().map(|trace| trace.sum);
        if proof.name()? != name || found != Some(sum) {
            return proof.fail(&format!("isn't {name}, with digits that sum to {sum}"));
        }
        if explained.fails != [Check::Codeword] {
            return proof.fail("fails another check than the codeword");
        }
        if proof.leaf() != Some(pop::LEAF) || !proof.signs_message_of(&chain_id) {
            return proof.fail("isn't at leaf 0 for the message of its keys");
        }
    }

    // The right message at leaf 0, a codeword, and a root that misses the key's in one half.
    let wrong_root = list("wrongRoot")?;
    let halves = ["firstHalf", "lastHalf", "zeroKey"];
    if wrong_root.len() != halves.len() {
        return Err("wrongRoot doesn't have its 3 entries".to_string());
    }
    for (proof, name) in wrong_root.iter().zip(halves) {
        proof.common(&chain_id)?;
        let explained = proof.explain();
        if proof.name()? != name || explained.fails != [Check::Root] {
            return proof.fail(&format!("isn't {name}, which fails the root alone"));
        }
        if proof.leaf() != Some(pop::LEAF) || !proof.signs_message_of(&chain_id) {
            return proof.fail("isn't at leaf 0 for the message of its keys");
        }
        let reached = explained.trace.unwrap().reached();
        let root = leanvm::root_of(&proof.xmss_pubkey);
        let differs = |bytes: std::ops::Range<usize>| bytes.map(|i| reached[i] != root[i]);
        let as_named = match name {
            "firstHalf" => differs(0..8).all(|d| d) && !differs(8..N).any(|d| d),
            "lastHalf" => !differs(0..8).any(|d| d) && differs(8..N).all(|d| d),
            _ => proof.xmss_pubkey == [0; 32] && reached != [0; N],
        };
        if !as_named {
            return proof.fail("doesn't reach a root that differs as its name says");
        }
    }

    // The two-layer proof is for one chain, and its file has it. It has the old size, and
    // nothing else is wrong with the request.
    let two_layer = one("twoLayer")?;
    if two_layer.is_some() == left_out.contains(&"twoLayer") {
        return Err("twoLayer is there and left out, or neither".to_string());
    }
    // Its message is the one of a chain, so only a file for another chain leaves it out.
    if two_layer.is_none() == (chain_id == fixtures::two_layer().chain_id) {
        return Err("twoLayer is left out, or isn't, against the chain ID".to_string());
    }
    if let Some(proof) = two_layer {
        proof.common(&chain_id)?;
        let old_size = proof.signature.len() == fixtures::TWO_LAYER_SIZE;
        if !old_size || proof.leaf() != Some(pop::LEAF) || !proof.signs_message_of(&chain_id) {
            return proof.fail("isn't a request of the old size for the message of its keys");
        }
    }

    // A proof for each other chain, which is right there. The proof for the chain of the file
    // would register, so it is left out.
    let other_chain = list("otherChain")?;
    let mut ids = Vec::new();
    for proof in &other_chain {
        proof.common(&chain_id)?;
        let id = proof.json.get("chainId").and_then(Json::as_str);
        let id = id.ok_or(format!("{} has no chainId", proof.at))?;
        ids.push(id.to_string());
        let other = ChainId::parse(id)?;
        if other == chain_id || !proof.verifies || proof.leaf() != Some(pop::LEAF) {
            return proof.fail("isn't a proof at leaf 0 for another chain");
        }
        if !proof.signs_message_of(&other) {
            return proof.fail("doesn't sign the message of its keys on its chain");
        }
    }
    let others = pop::other_chains().map(|id| id.to_hex());
    for id in &others {
        let here = *id == chain_id.to_hex();
        if here != left_out.contains(&format!("otherChain.{id}").as_str()) {
            return Err(format!(
                "otherChain.{id} is left out, or isn't, against the chain ID"
            ));
        }
    }
    all_there("otherChain", ids, others.to_vec())?;

    // Nothing else is left out, and nothing twice.
    let mut can_be_left_out = vec!["twoLayer".to_string()];
    can_be_left_out.extend(pop::WRONG_MESSAGES.map(|name| format!("wrongMessage.{name}")));
    can_be_left_out.extend(others.iter().map(|id| format!("otherChain.{id}")));
    for (i, name) in left_out.iter().enumerate() {
        let known = can_be_left_out.iter().any(|allowed| allowed == name);
        if !known || left_out[..i].contains(name) {
            return Err(format!("leftOut has {name}"));
        }
    }
    if left_out.len() != file.get("leftOut").and_then(Json::as_array).unwrap().len() {
        return Err("leftOut has something that isn't a name".to_string());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::case::tests::{TempDir, sample};
    use crate::pop::{self, ChainId};

    fn checked(path: &Path) -> Result<usize, String> {
        check(&[path.to_path_buf()])
    }

    /// The sample of cases passes as a list and as directories.
    #[test]
    fn written_cases_pass() {
        let dir = TempDir::new("check-pass");
        sample().write(&dir.0);
        assert_eq!(checked(&dir.0.join("cases.json")), Ok(0));
        for suite in ["valid", "tampered", "length", "codeword"] {
            assert_eq!(checked(&dir.0.join("verify").join(suite)), Ok(0), "{suite}");
        }
        let all: Vec<_> = ["valid", "codeword"]
            .iter()
            .map(|suite| dir.0.join("verify").join(suite))
            .collect();
        assert_eq!(check(&all), Ok(0));
    }

    /// A case with another output than leanVM's answer is counted, in its directory and in the
    /// list, where its entry differs too.
    #[test]
    fn another_output_is_counted() {
        let dir = TempDir::new("check-output");
        sample().write(&dir.0);
        let file = dir.0.join("verify/valid/leaf_00000000/data.yaml");
        let text = fs::read_to_string(&file).unwrap();
        fs::write(&file, text.replace("output: true", "output: false")).unwrap();
        assert_eq!(checked(&dir.0.join("verify/valid")), Ok(1));
        assert_eq!(checked(&dir.0.join("cases.json")), Ok(1));

        // A changed signature: leanVM rejects it, and the entry still says that it verifies.
        let changed = text.replace("output: true", "output: false");
        let at = changed.find("signature: '0x").unwrap() + "signature: '0x".len() + 8;
        let digit = if &changed[at..at + 1] == "0" {
            "1"
        } else {
            "0"
        };
        fs::write(
            &file,
            format!("{}{digit}{}", &changed[..at], &changed[at + 1..]),
        )
        .unwrap();
        assert_eq!(checked(&dir.0.join("verify/valid")), Ok(0));
        assert_eq!(checked(&dir.0.join("cases.json")), Ok(2));
    }

    /// The entry of a case has to say what its bytes say: the leaf, and the checks that fail.
    #[test]
    fn an_entry_that_says_something_else_is_counted() {
        let dir = TempDir::new("check-entry");
        sample().write(&dir.0);
        let list = dir.0.join("cases.json");
        let text = fs::read_to_string(&list).unwrap();
        for (from, to, wrong) in [
            ("\"leaf\": 0,", "\"leaf\": 1,", 4),
            ("\"fails\": [\"root\"]", "\"fails\": [\"codeword\"]", 3),
            ("\"fails\": [\"size\"]", "\"fails\": []", 4),
            ("\"leaf\": null", "\"leaf\": 0", 1),
        ] {
            assert!(text.contains(from), "{from}");
            fs::write(&list, text.replace(from, to)).unwrap();
            assert_eq!(checked(&list), Ok(wrong), "{from}");
        }
    }

    /// A list has to have every case that is under it, and a case that it has must be there.
    #[test]
    fn a_list_and_its_directories_have_the_same_cases() {
        let dir = TempDir::new("check-list");
        sample().write(&dir.0);
        let list = dir.0.join("cases.json");
        let extra = dir.0.join("verify/valid/extra");
        fs::create_dir_all(&extra).unwrap();
        fs::copy(
            dir.0.join("verify/valid/sum_133/data.yaml"),
            extra.join("data.yaml"),
        )
        .unwrap();
        assert_eq!(checked(&list), Ok(1));
        fs::remove_dir_all(&extra).unwrap();
        assert_eq!(checked(&list), Ok(0));

        fs::remove_dir_all(dir.0.join("verify/valid/sum_133")).unwrap();
        assert!(checked(&list).unwrap_err().contains("sum_133"));
    }

    /// What isn't a list, a directory of cases or a file of signatures is an error, and so is
    /// one with nothing in it.
    #[test]
    fn what_has_no_cases_is_an_error() {
        let dir = TempDir::new("check-errors");
        assert!(checked(&dir.0).is_err());
        assert!(checked(&dir.0.join("missing")).is_err());
        assert!(checked(&dir.0.join("missing.json")).is_err());
        for (name, text) in [
            ("empty.json", "{\"cases\": []}"),
            ("none.json", "{\"proofs\": []}"),
            ("text.json", "not JSON"),
            ("fields.json", "{\"proofs\": [{\"signature\": \"0x00\"}]}"),
        ] {
            fs::write(dir.0.join(name), text).unwrap();
            assert!(checked(&dir.0.join(name)).is_err(), "{name}");
        }
        fs::create_dir_all(dir.0.join("cases/one")).unwrap();
        fs::write(dir.0.join("cases/one/data.yaml"), "input:\n").unwrap();
        assert!(checked(&dir.0.join("cases")).is_err());
    }

    /// The file of proofs of a chain, with 6 proofs that register.
    fn proofs_file() -> Json {
        static FILE: std::sync::OnceLock<Json> = std::sync::OnceLock::new();
        let file = FILE.get_or_init(|| Json::parse(&pop::file(&ChainId::FORGE, 6)).unwrap());
        file.clone()
    }

    /// The value at a path of fields and of positions in a list.
    fn at<'a>(json: &'a mut Json, path: &[&str]) -> &'a mut Json {
        path.iter().fold(json, |json, step| match json {
            Json::Object(fields) => {
                let field = fields.iter_mut().find(|(name, _)| name == step);
                &mut field.unwrap_or_else(|| panic!("no {step}")).1
            }
            Json::Array(items) => &mut items[step.parse::<usize>().unwrap()],
            _ => panic!("nothing at {step}"),
        })
    }

    /// The error of the check of the file of proofs after a change to it.
    fn refused(change: impl FnOnce(&mut Json)) -> String {
        let mut file = proofs_file();
        assert_eq!(proofs(&file), Ok(()));
        change(&mut file);
        proofs(&file).expect_err("the check accepts a changed file")
    }

    fn swap(json: &mut Json, list: &str, a: usize, b: usize) {
        let Json::Array(items) = at(json, &[list]) else {
            panic!("{list} isn't a list")
        };
        items.swap(a, b);
    }

    fn remove(json: &mut Json, field: &str) -> Json {
        let Json::Object(fields) = json else {
            panic!("not an object")
        };
        let at = fields.iter().position(|(name, _)| name == field).unwrap();
        fields.remove(at).1
    }

    /// The check of a file of proofs reads each entry from its bytes, so an entry in the place
    /// of another one is refused, whatever the two say of themselves.
    #[test]
    fn an_entry_in_the_place_of_another_is_refused() {
        // Two leaves in each other's place, and a leaf of one bit among the ones of several.
        let error = refused(|file| swap(file, "leafPowersOfTwo", 3, 4));
        assert_eq!(error, "leafPowersOfTwo[3] isn't at leaf 0x00000008");
        let error = refused(|file| {
            let entry = at(file, &["leafPowersOfTwo", "0"]).clone();
            *at(file, &["leafSeveralBits", "1"]) = entry;
        });
        assert_eq!(error, "leafSeveralBits[1] isn't at leaf 0x00010001");

        // A proof that registers among the requests that are wrong in their leaf.
        let error = refused(|file| {
            let entry = at(file, &["proofs", "1"]).clone();
            *at(file, &["leafPowersOfTwo", "0"]) = entry;
        });
        assert_eq!(error, "leafPowersOfTwo[0] isn't at leaf 0x00000001");

        // The two digit sums, and the two halves of the root, under each other's name.
        let error = refused(|file| swap(file, "notCodeword", 0, 1));
        assert!(error.starts_with("notCodeword[0] isn't sum132"), "{error}");
        let error = refused(|file| {
            *at(file, &["notCodeword", "0", "name"]) = Json::string("sum134");
            *at(file, &["notCodeword", "1", "name"]) = Json::string("sum132");
        });
        assert!(error.starts_with("notCodeword[0] isn't sum132"), "{error}");
        let error = refused(|file| swap(file, "wrongRoot", 0, 1));
        assert!(error.starts_with("wrongRoot[0] isn't firstHalf"), "{error}");
        let error = refused(|file| {
            *at(file, &["wrongRoot", "0", "name"]) = Json::string("lastHalf");
            *at(file, &["wrongRoot", "1", "name"]) = Json::string("firstHalf");
            swap(file, "wrongRoot", 0, 1);
        });
        assert_eq!(
            error,
            "wrongRoot[0] doesn't reach a root that differs as its name says"
        );

        // A request that fails the codeword among the ones that fail the root, and a proof
        // among the ones that fail the codeword.
        let error = refused(|file| {
            let mut entry = at(file, &["notCodeword", "0"]).clone();
            *at(&mut entry, &["name"]) = Json::string("zeroKey");
            *at(file, &["wrongRoot", "2"]) = entry;
        });
        assert!(error.starts_with("wrongRoot[2] isn't zeroKey"), "{error}");
        let error = refused(|file| {
            let mut entry = at(file, &["wrongMessage", "0"]).clone();
            *at(&mut entry, &["name"]) = Json::string("sum132");
            *at(file, &["notCodeword", "0"]) = entry;
        });
        assert!(error.starts_with("notCodeword[0] isn't sum132"), "{error}");

        // A wrong message under the name of another one, and the right message among them.
        let error = refused(|file| {
            *at(file, &["wrongMessage", "0", "name"]) = Json::string("noChainId");
        });
        assert_eq!(
            error,
            "wrongMessage[0] doesn't have the message that noChainId computes"
        );
        let error = refused(|file| {
            let mut entry = at(file, &["proofs", "1"]).clone();
            let Json::Object(fields) = &mut entry else {
                panic!("an entry is an object")
            };
            fields.insert(0, ("name".to_string(), Json::string("noDomain")));
            *at(&mut entry, &["registers"]) = Json::Bool(false);
            *at(file, &["wrongMessage", "0"]) = entry;
        });
        assert!(error.contains("wrongMessage[0]"), "{error}");

        // A proof that doesn't end with zeros where the one that does goes, and a first proof
        // without the high bit of its randomizer.
        let error = refused(|file| {
            let entry = at(file, &["proofs", "1"]).clone();
            *at(file, &["zeroLastSibling"]) = entry;
        });
        assert!(
            error.starts_with("zeroLastSibling isn't a proof"),
            "{error}"
        );
        let mut file = proofs_file();
        let clear = (1..6).find(|i| {
            let signature = at(&mut file, &["proofs", &i.to_string(), "signature"]);
            signature.as_bytes().unwrap()[RANDOMIZER_AT] & 0x80 == 0
        });
        let clear = clear.expect("a proof with the bit clear");
        let error = refused(|file| swap(file, "proofs", 0, clear));
        assert!(
            error.starts_with("proofs[0] doesn't have the high bit"),
            "{error}"
        );

        // A proof for this chain among the ones for other chains, and one under another
        // chain ID than its own.
        let error = refused(|file| {
            let other = at(file, &["otherChain", "1", "chainId"]).clone();
            *at(file, &["otherChain", "0", "chainId"]) = other;
        });
        assert_eq!(
            error,
            "otherChain[0] doesn't sign the message of its keys on its chain"
        );
        let error = refused(|file| {
            let mut entry = at(file, &["proofs", "1"]).clone();
            let Json::Object(fields) = &mut entry else {
                panic!("an entry is an object")
            };
            fields.insert(0, ("chainId".to_string(), Json::string("0x7a69")));
            *at(file, &["otherChain", "0"]) = entry;
        });
        assert!(error.starts_with("otherChain[0]"), "{error}");
    }

    /// What an entry says of itself has to be what its bytes say: its leaf, whether it
    /// verifies, and whether it registers.
    #[test]
    fn what_an_entry_says_of_itself_is_checked() {
        for (path, value, error) in [
            (
                &["proofs", "2", "registers"][..],
                Json::Bool(false),
                "proofs[2] has another registers than what a contract does",
            ),
            (
                &["leafPowersOfTwo", "31", "registers"],
                Json::Bool(true),
                "leafPowersOfTwo[31] has another registers than what a contract does",
            ),
            (
                &["wrongMessage", "14", "registers"],
                Json::Bool(true),
                "wrongMessage[14] has another registers than what a contract does",
            ),
            (
                &["otherChain", "1", "registers"],
                Json::Bool(true),
                "otherChain[1] has another registers than what a contract does",
            ),
            (
                &["notCodeword", "1", "verifies"],
                Json::Bool(true),
                "notCodeword[1] has another verifies than leanVM's answer",
            ),
            (
                &["twoLayer", "verifies"],
                Json::Bool(true),
                "twoLayer has another verifies than leanVM's answer",
            ),
            (
                &["leafSeveralBits", "0", "verifies"],
                Json::Bool(false),
                "leafSeveralBits[0] has another verifies than leanVM's answer",
            ),
            (
                &["leafPowersOfTwo", "8", "leafIndex"],
                Json::Number(0),
                "leafPowersOfTwo[8] has another leafIndex than its signature starts with",
            ),
            (
                &["zeroLastSibling", "pqData"],
                Json::string("0x00"),
                "the pqData of zeroLastSibling isn't 32 bytes",
            ),
            (
                &["chainId"],
                Json::string("0x07a69"),
                "chainId isn't a number in hex with no zeros before it",
            ),
            (
                &["chainId"],
                Json::string("0x7a6a"),
                "proofs[0] has another registers than what a contract does",
            ),
            (
                &["popDomain"],
                Json::hex(&[0; 32]),
                "popDomain isn't the hash of the name of the message",
            ),
        ] {
            assert_eq!(refused(|file| *at(file, path) = value), error);
        }
    }

    /// A file has every entry, or `leftOut` names the ones that it lacks, and only the ones
    /// that would register on its chain can be left out.
    #[test]
    fn what_a_file_lacks_is_named_and_has_a_reason() {
        let names =
            |names: &[&str]| Json::Array(names.iter().map(|name| Json::string(name)).collect());
        let error = refused(|file| drop(remove(file, "twoLayer")));
        assert_eq!(error, "twoLayer is there and left out, or neither");
        let error = refused(|file| *at(file, &["leftOut"]) = names(&["twoLayer"]));
        assert_eq!(error, "twoLayer is there and left out, or neither");
        // The file is for the chain of the two-layer proof, so it can't leave it out and say so.
        let error = refused(|file| {
            drop(remove(file, "twoLayer"));
            *at(file, &["leftOut"]) = names(&["twoLayer"]);
        });
        assert_eq!(
            error,
            "twoLayer is left out, or isn't, against the chain ID"
        );

        fn pop(list: &'static str) -> impl FnOnce(&mut Json) {
            move |file: &mut Json| {
                let Json::Array(items) = at(file, &[list]) else {
                    panic!("{list} isn't a list")
                };
                items.pop();
            }
        }
        assert_eq!(
            refused(pop("wrongMessage")),
            "wrongMessage has no nextChainId"
        );
        let error = refused(pop("otherChain"));
        assert!(error.starts_with("otherChain has no 0x1020304"), "{error}");
        let error = refused(pop("leafPowersOfTwo"));
        assert!(
            error.starts_with("leafPowersOfTwo doesn't have an entry for each"),
            "{error}"
        );
        assert!(refused(pop("leafSeveralBits")).starts_with("leafSeveralBits doesn't"));
        assert!(refused(pop("notCodeword")).starts_with("notCodeword doesn't"));
        assert!(refused(pop("wrongRoot")).starts_with("wrongRoot doesn't"));
        assert_eq!(
            refused(|file| drop(remove(file, "zeroLastSibling"))),
            "no zeroLastSibling"
        );
        assert_eq!(
            refused(|file| *at(file, &["proofs"]) = names(&[])),
            "no proofs"
        );

        // Left out with no reason: the wrong message isn't the right one on this chain.
        let error = refused(|file| {
            let Json::Array(items) = at(file, &["wrongMessage"]) else {
                panic!("a list")
            };
            items.remove(6);
            *at(file, &["leftOut"]) = names(&["wrongMessage.zeroChainId"]);
        });
        assert!(
            error.starts_with("wrongMessage.zeroChainId is left out"),
            "{error}"
        );
        let error = refused(|file| *at(file, &["leftOut"]) = names(&["proofs"]));
        assert_eq!(error, "leftOut has proofs");
        let error = refused(|file| *at(file, &["leftOut"]) = names(&["wrongMessage.noSuchName"]));
        assert_eq!(error, "leftOut has wrongMessage.noSuchName");
        let error = refused(|file| {
            *at(file, &["leftOut"]) = Json::Array(vec![Json::Number(1)]);
        });
        assert_eq!(error, "leftOut has something that isn't a name");

        // The entries of a list in another order, and a field that the file doesn't have.
        let error = refused(|file| swap(file, "wrongMessage", 0, 1));
        assert!(
            error.starts_with("wrongMessage has [\"noChainId\", \"noDomain\""),
            "{error}"
        );
        let error = refused(|file| {
            let Json::Object(fields) = file else {
                panic!("an object")
            };
            fields.push(("fullKey".to_string(), Json::Array(vec![])));
        });
        assert_eq!(error, "fullKey isn't a field of a file of proofs");
    }

    /// The check of the committed file of proofs, as `check` runs it: a file with an entry in
    /// the place of another one is an error, where a wrong `verifies` is counted.
    #[test]
    fn check_reads_a_file_of_proofs() {
        let dir = TempDir::new("check-proofs");
        let path = dir.0.join("pop.json");
        fs::write(&path, proofs_file().to_text()).unwrap();
        assert_eq!(checked(&path), Ok(0));

        let mut file = proofs_file();
        swap(&mut file, "leafPowersOfTwo", 0, 1);
        fs::write(&path, file.to_text()).unwrap();
        let error = checked(&path).unwrap_err();
        assert!(
            error.ends_with("leafPowersOfTwo[0] isn't at leaf 0x00000001"),
            "{error}"
        );

        let mut file = proofs_file();
        *at(&mut file, &["wrongRoot", "0", "verifies"]) = Json::Bool(true);
        fs::write(&path, file.to_text()).unwrap();
        assert_eq!(checked(&path), Ok(1));
    }

    /// The signatures of a file of proofs are the ones that it says. A signature that doesn't
    /// verify where the file says it does is counted, and so is the other way around.
    #[test]
    fn signatures_of_a_file() {
        let dir = TempDir::new("check-signatures");
        let file = dir.0.join("pop.json");
        let text = pop::file(&ChainId::from_u64(5), 1);
        fs::write(&file, &text).unwrap();
        assert_eq!(checked(&file), Ok(0));

        fs::write(
            &file,
            text.replacen("\"verifies\": true", "\"verifies\": false", 1),
        )
        .unwrap();
        assert_eq!(checked(&file), Ok(1));

        let message = Json::parse(&text).unwrap();
        let message = message.get("wrongMessage").unwrap().as_array().unwrap()[0]
            .get("message")
            .unwrap()
            .as_str()
            .unwrap()
            .to_string();
        let other = format!("0x{}", "00".repeat(32));
        fs::write(&file, text.replace(&message, &other)).unwrap();
        assert_eq!(checked(&file), Ok(1));

        fs::write(
            &file,
            text.replacen("\"verifies\": true", "\"verifies\": 1", 1),
        )
        .unwrap();
        assert!(checked(&file).is_err());
    }
}
