//! A case, its `data.yaml`, and the files of `vectors/` that the generator writes, with
//! `cases.json`, the list of every case.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crate::bytes::{hex, unhex};
use crate::explain::{Check, Explained, explain};
use crate::json::Json;
use crate::leanvm::{self, Answer, Digest, Key, LeafIndex};

/// The list of every case, at the top of `vectors/`.
pub const CASES_JSON: &str = "cases.json";

/// What the generator writes at the top of `vectors/`: the list, the proofs of possession, and
/// the directories of its cases and of its traces. It replaces all of it on each run.
const OURS: [&str; 4] = [CASES_JSON, "leanxmss_pop.json", "verify", "trace"];

/// What else is at the top of `vectors/`: leanVM's files, which `sync-vectors.sh` writes, the
/// sums of `sums.sh`, and the README.
const NOT_OURS: [&str; 3] = ["leanvm", "SHA256SUMS", "README.md"];

/// The key, the message and the signature of a case. Any of them can have a wrong size.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    pub key: Vec<u8>,
    pub message: Vec<u8>,
    pub signature: Vec<u8>,
}

impl Input {
    pub fn new(key: &[u8], message: &[u8], signature: &[u8]) -> Self {
        Self {
            key: key.to_vec(),
            message: message.to_vec(),
            signature: signature.to_vec(),
        }
    }

    pub fn explain(&self) -> Explained {
        explain(&self.key, &self.message, &self.signature)
    }

    /// What leanVM's `verify` answers.
    pub fn verify(&self) -> Answer {
        leanvm::verify(&self.key, &self.message, &self.signature)
    }

    /// The text of the `data.yaml` of a case with this input and `output`: the three fields in
    /// single quotes, and then the output. The loaders of forge, of the Lean check and of
    /// sys-asm split the file on its quotes, so they depend on this exact form.
    pub fn data_yaml(&self, output: Answer) -> String {
        format!(
            "input:\n  public_key: '{}'\n  message: '{}'\n  signature: '{}'\noutput: {}\n",
            hex(&self.key),
            hex(&self.message),
            hex(&self.signature),
            output.as_str()
        )
    }

    /// The input and the output of a `data.yaml`.
    pub fn parse_data_yaml(text: &str) -> Result<(Self, Answer), String> {
        let parts: Vec<_> = text.split('\'').collect();
        let [a, key, b, message, c, signature, output] = parts[..] else {
            return Err("it doesn't have three values in single quotes".to_string());
        };
        if [a, b, c] != ["input:\n  public_key: ", "\n  message: ", "\n  signature: "] {
            return Err("it doesn't have public_key, message and signature in this order".into());
        }
        let output = output
            .strip_prefix("\noutput: ")
            .and_then(|output| output.strip_suffix('\n'))
            .and_then(Answer::parse)
            .ok_or("it doesn't end with an output of true, false or null")?;
        let input = Self {
            key: unhex(key)?,
            message: unhex(message)?,
            signature: unhex(signature)?,
        };
        Ok((input, output))
    }
}

/// The kind of key that a case is under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A secret key pruned to the leaf of the case.
    Pruned,
    /// A secret key over a range of leaves.
    Range,
    /// No secret key: the key has the root that the signature reaches, or one chosen for the
    /// case.
    Built,
    /// The key of the spec for its seed, over the 2^32 leaves.
    Full,
}

impl Kind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Pruned => "pruned",
            Self::Range => "range",
            Self::Built => "built",
            Self::Full => "full",
        }
    }
}

/// What a case is made for. The generator stops unless `explain` finds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Meant {
    /// It verifies.
    Verifies,
    /// These checks fail and the others pass.
    Fails(Vec<Check>),
    /// Some check fails. For a change to what the digest hashes: the new digest is a codeword
    /// about once in 140,000, so almost every such case fails the codeword and the root at once.
    Rejected,
}

/// A `verify` case.
#[derive(Clone, Debug)]
pub struct Case {
    /// The directory of the case, from `vectors/`.
    pub path: String,
    pub suite: String,
    pub family: String,
    pub input: Input,
    pub kind: Kind,
    pub meant: Meant,
    /// The path of the case that this one is a change of.
    pub base: Option<String>,
    /// Whether the generator writes its `data.yaml`. `sync-vectors.sh` writes leanVM's.
    pub written: bool,
}

impl Case {
    /// A case of ours, at `verify/<suite>/<name>`.
    pub fn new(
        suite: &str,
        family: &str,
        name: &str,
        kind: Kind,
        meant: Meant,
        input: Input,
    ) -> Self {
        let plain = |text: &str| {
            !text.is_empty()
                && text
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        };
        assert!(
            plain(suite) && plain(family) && plain(name),
            "{suite} {family} {name}"
        );
        Self {
            path: format!("verify/{suite}/{name}"),
            suite: suite.to_string(),
            family: family.to_string(),
            input,
            kind,
            meant,
            base: None,
            written: true,
        }
    }

    /// The same case, as a change of `base`.
    pub fn based_on(mut self, base: &Case) -> Self {
        self.base = Some(base.path.clone());
        self
    }

    /// The entry of the case in `cases.json`. What it says about the case is what `explain`
    /// finds in its bytes, and nothing of it comes from how the case was made.
    fn entry(&self) -> Json {
        let explained = self.input.explain();
        let output = match explained.answer() {
            Answer::True => Json::Bool(true),
            Answer::False => Json::Bool(false),
            Answer::Null => Json::Null,
        };
        let fails = explained
            .fails
            .iter()
            .map(|check| Json::string(check.as_str()));
        let mut fields = vec![
            ("path", Json::string(&self.path)),
            ("suite", Json::string(&self.suite)),
            ("family", Json::string(&self.family)),
            (
                "leaf",
                explained
                    .leaf
                    .map_or(Json::Null, |leaf| Json::Number(leaf.into())),
            ),
            ("key", Json::string(self.kind.as_str())),
            ("output", output),
            ("fails", Json::Array(fails.collect())),
        ];
        if let Some(base) = &self.base {
            fields.push(("base", Json::string(base)));
        }
        Json::Object(
            fields
                .into_iter()
                .map(|(name, value)| (name.to_string(), value))
                .collect(),
        )
    }
}

/// The digest that each one-time key signs, over a set of signatures. A one-time key that signs
/// two digests gives away enough of its chains to forge with, so no key of the vectors does,
/// test key or not.
///
/// A signature counts when its path reaches the root of its key: its chain values are then the
/// key's at the digits of its digest, codeword or not. A change of a signature that no longer
/// reaches the root opens nothing new.
#[derive(Default)]
pub struct Openings {
    opened: BTreeMap<(Key, LeafIndex), (Digest, String)>,
}

impl Openings {
    /// Counts the signature of `name`. It is an error when its one-time key signs another
    /// digest in a signature counted before.
    pub fn record(&mut self, name: &str, input: &Input) -> Result<(), String> {
        let explained = input.explain();
        let (Some(trace), Some(leaf)) = (explained.trace, explained.leaf) else {
            return Ok(());
        };
        if explained.fails.contains(&Check::Root) {
            return Ok(());
        }
        let key: Key = input.key[..].try_into().unwrap();
        let (digest, first) = self
            .opened
            .entry((key, leaf))
            .or_insert_with(|| (trace.digest, name.to_string()));
        match *digest == trace.digest {
            true => Ok(()),
            false => Err(format!(
                "{name} and {first} are signatures of two digests by the one-time key at leaf \
                 {leaf:#010x} of {}",
                hex(&key)
            )),
        }
    }
}

/// Whether a case is one of leanVM's two `digit_sum` cases. leanVM made them with its secret
/// key, so its test key signs three digests at the leaf of its test signature. They are the one
/// exception to `Openings`, and their `format.md` says so.
pub fn opened_by_leanvm(suite: &str, family: &str) -> bool {
    (suite, family) == ("leanvm", "digit_sum")
}

/// The cases and the other files of a run, before they are written.
#[derive(Default)]
pub struct Vectors {
    cases: Vec<Case>,
    /// The files that aren't cases, by their path from `vectors/`.
    files: BTreeMap<String, Vec<u8>>,
    /// The signatures of those files, each with a name that says where it is.
    signatures: Vec<(String, Input)>,
}

impl Vectors {
    /// Adds a case. It stops unless leanVM's `verify` and `explain` give the same answer for it,
    /// and unless it fails the checks that it is meant to fail.
    pub fn add(&mut self, case: Case) {
        let path = &case.path;
        assert!(
            self.cases.iter().all(|other| other.path != *path),
            "two cases at {path}"
        );
        let explained = case.input.explain();
        assert_eq!(
            explained.answer(),
            case.input.verify(),
            "{path}: explain and leanVM's verify"
        );
        match &case.meant {
            Meant::Verifies => assert_eq!(explained.fails, [], "{path} has to verify"),
            Meant::Fails(checks) => assert_eq!(explained.fails, *checks, "{path}"),
            Meant::Rejected => assert!(!explained.fails.is_empty(), "{path} has to be rejected"),
        }
        if let Some(base) = &case.base {
            assert!(
                self.cases.iter().any(|other| other.path == *base),
                "{path} has no base"
            );
        }
        self.cases.push(case);
    }

    /// Adds a file that isn't a case, under one of the names that the generator owns.
    pub fn add_file(&mut self, path: &str, bytes: Vec<u8>) {
        assert!(owned(path), "{path} isn't a file of the generator");
        assert!(
            self.files.insert(path.to_string(), bytes).is_none(),
            "two files at {path}"
        );
    }

    /// Puts the cases of each family next to each other. The families stay in the order in
    /// which their first cases were added, and so do the cases of a family.
    pub fn group_families(&mut self) {
        let mut families: Vec<(String, String)> = Vec::new();
        for case in &self.cases {
            let family = (case.suite.clone(), case.family.clone());
            if !families.contains(&family) {
                families.push(family);
            }
        }
        let place = |case: &Case| {
            let same =
                |family: &(String, String)| family.0 == case.suite && family.1 == case.family;
            families.iter().position(same)
        };
        self.cases.sort_by_key(place);
    }

    /// Adds a signature of a file that isn't a case, for the check of the one-time keys.
    pub fn add_signature(&mut self, name: &str, input: Input) {
        self.signatures.push((name.to_string(), input));
    }

    pub fn cases(&self) -> &[Case] {
        &self.cases
    }

    /// The file at a path from `vectors/`, when it is one that isn't a case.
    #[cfg(test)]
    pub fn file(&self, path: &str) -> Option<&[u8]> {
        self.files.get(path).map(Vec::as_slice)
    }

    /// Fails if a one-time key signs two digests over the cases and the signatures of the
    /// other files, leanVM's exception aside.
    pub fn opened_once(&self) -> Result<(), String> {
        let mut openings = Openings::default();
        self.cases
            .iter()
            .filter(|case| !opened_by_leanvm(&case.suite, &case.family))
            .try_for_each(|case| openings.record(&case.path, &case.input))?;
        self.signatures
            .iter()
            .try_for_each(|(name, input)| openings.record(name, input))
    }

    /// `cases.json`: every case, in the order they were added.
    pub fn cases_json(&self) -> String {
        let entries = self.cases.iter().map(Case::entry).collect();
        Json::object([("cases", Json::Array(entries))]).to_text()
    }

    /// Every file that the generator writes, by its path from `vectors/`.
    pub fn files(&self) -> BTreeMap<String, Vec<u8>> {
        let mut files = self.files.clone();
        for case in self.cases.iter().filter(|case| case.written) {
            let text = case.input.data_yaml(case.input.verify());
            let path = format!("{}/data.yaml", case.path);
            assert!(owned(&path), "{path} isn't a file of the generator");
            assert!(files.insert(path, text.into_bytes()).is_none());
        }
        assert!(
            files
                .insert(CASES_JSON.to_string(), self.cases_json().into_bytes())
                .is_none()
        );
        files
    }

    /// Writes the files to `dir`, in place of what the generator wrote there before. It leaves
    /// what isn't its own.
    pub fn write(&self, dir: &Path) {
        fs::create_dir_all(dir).unwrap();
        for name in OURS {
            let path = dir.join(name);
            if path.is_dir() {
                fs::remove_dir_all(&path).unwrap();
            } else if path.exists() {
                fs::remove_file(&path).unwrap();
            }
        }
        for (path, bytes) in self.files() {
            let path = dir.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, bytes).unwrap();
        }
    }
}

/// Whether a path from `vectors/` is one that the generator owns.
fn owned(path: &str) -> bool {
    OURS.iter().any(|name| {
        path == *name
            || path
                .strip_prefix(name)
                .is_some_and(|rest| rest.starts_with('/'))
    })
}

/// The files of `dir` that the generator owns, by their path from it.
pub fn owned_files(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    fn collect(dir: &Path, path: &str, files: &mut BTreeMap<String, Vec<u8>>) {
        let full = dir.join(path);
        if full.is_dir() {
            for entry in fs::read_dir(&full).unwrap() {
                let name = entry
                    .unwrap()
                    .file_name()
                    .into_string()
                    .expect("a name in UTF-8");
                collect(dir, &format!("{path}/{name}"), files);
            }
        } else if full.exists() {
            files.insert(path.to_string(), fs::read(&full).unwrap());
        }
    }
    let mut files = BTreeMap::new();
    for name in OURS {
        collect(dir, name, &mut files);
    }
    files
}

/// How the files that the generator owns in `committed` differ from `written`, the files of a
/// run by their path, one line for each file. It also names what is at the top of `committed`
/// and has no writer.
pub fn differences(written: &BTreeMap<String, Vec<u8>>, committed: &Path) -> Vec<String> {
    let committed_files = owned_files(committed);
    let mut lines = Vec::new();
    for (path, bytes) in written {
        match committed_files.get(path) {
            None => lines.push(format!("{path} is missing")),
            Some(other) if other != bytes => {
                lines.push(format!("{path} isn't what the generator writes"))
            }
            Some(_) => {}
        }
    }
    for path in committed_files
        .keys()
        .filter(|path| !written.contains_key(*path))
    {
        lines.push(format!("{path} isn't a file that the generator writes"));
    }
    if let Ok(entries) = fs::read_dir(committed) {
        let mut names: Vec<_> = entries
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|name| !OURS.contains(&name.as_str()) && !NOT_OURS.contains(&name.as_str()))
            .collect();
        names.sort();
        lines.extend(
            names
                .into_iter()
                .map(|name| format!("{name} has no writer")),
        );
    }
    lines
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::build::{self, OneTimeKey, Pattern};
    use crate::bytes::{labeled, labeled_message};
    use crate::leanvm::{KEY_SIZE, MESSAGE_SIZE, SIGNATURE_SIZE, SecretKey, TARGET_SUM};
    use std::path::PathBuf;

    /// A directory for a test, which is removed when the test ends.
    pub struct TempDir(pub PathBuf);

    impl TempDir {
        pub fn new(name: &str) -> Self {
            let dir = std::env::temp_dir().join(format!(
                "leanxmss-vectors-test-{}-{name}",
                std::process::id()
            ));
            if dir.exists() {
                fs::remove_dir_all(&dir).unwrap();
            }
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    /// A few cases of each kind: signed under a pruned key, changed, built from chain values
    /// and from chain starts, with a digest that isn't a codeword, and with a wrong size.
    pub fn sample() -> Vectors {
        let mut vectors = Vectors::default();
        let mut valid = Vec::new();
        for leaf in [0, 0xffff_ffff, 0xa5c3_7e19] {
            let name = format!("leaf_{leaf:08x}");
            let secret = SecretKey::over(&labeled(&format!("sample key {name}")), leaf..=leaf);
            let message = labeled_message(&format!("sample message {name}"));
            let signature = secret.sign(&message, leaf).to_bytes();
            let input = Input::new(&secret.public_key(), &message, &signature);
            let case = Case::new(
                "valid",
                "named",
                &name,
                Kind::Pruned,
                Meant::Verifies,
                input,
            );
            vectors.add(case.clone());
            valid.push(case);
        }

        for base in &valid {
            let name = base.path.rsplit('/').next().unwrap();
            let mut input = base.input.clone();
            input.signature[SIGNATURE_SIZE - 1] ^= 1;
            let meant = Meant::Fails(vec![Check::Root]);
            let case = Case::new(
                "tampered",
                "sibling",
                &format!("last_sibling_{name}"),
                Kind::Pruned,
                meant,
                input,
            );
            vectors.add(case.based_on(base));

            let mut input = base.input.clone();
            input.message[0] ^= 1;
            let case = Case::new(
                "tampered",
                "message",
                &format!("message_{name}"),
                Kind::Pruned,
                Meant::Rejected,
                input,
            );
            vectors.add(case.based_on(base));

            let mut input = base.input.clone();
            input.signature.pop();
            let meant = Meant::Fails(vec![Check::Size]);
            let case = Case::new(
                "length",
                "shorter",
                &format!("shorter_{name}"),
                Kind::Pruned,
                meant,
                input,
            );
            vectors.add(case.based_on(base));
        }

        for sum in [TARGET_SUM - 1, TARGET_SUM, TARGET_SUM + 1] {
            let label = format!("sample sum {sum}");
            let (param, leaf) = (build::drawn(&format!("{label} parameter")), 0x0000_0100);
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = build::drawn_path(&label);
            let key = one_time.key(&path);
            let root = one_time.root(&path);
            let mut message = [0; MESSAGE_SIZE];
            message[..32].copy_from_slice(&leanvm::hash(&key));
            let first = build::drawn(&format!("{label} randomizer"));
            let randomizer =
                build::search_randomizer(&param, &root, leaf, &message, &first, Pattern::sum(sum));
            let signature = one_time
                .sign_for(&root, &message, &randomizer, &path)
                .to_bytes();
            let input = Input::new(&key, &message, &signature);
            let (suite, meant) = match sum == TARGET_SUM {
                true => ("valid", Meant::Verifies),
                false => ("codeword", Meant::Fails(vec![Check::Codeword])),
            };
            vectors.add(Case::new(
                suite,
                "sum",
                &format!("sum_{sum}"),
                Kind::Built,
                meant,
                input,
            ));
        }

        let input = Input::new(&[0; 35], &[0xff; 37], &[]);
        let meant = Meant::Fails(vec![Check::Size]);
        vectors.add(Case::new(
            "length",
            "empty",
            "empty_signature",
            Kind::Built,
            meant,
            input,
        ));
        vectors
    }

    #[test]
    fn data_yaml_reads_back() {
        for case in sample().cases() {
            let output = case.input.verify();
            let text = case.input.data_yaml(output);
            assert_eq!(
                Input::parse_data_yaml(&text),
                Ok((case.input.clone(), output))
            );
        }
        let input = Input::new(&[0xab], &[], &[1, 2]);
        assert_eq!(
            input.data_yaml(Answer::Null),
            "input:\n  public_key: '0xab'\n  message: '0x'\n  signature: '0x0102'\noutput: null\n"
        );
    }

    /// A file in another form isn't a case: other fields, another order, no newline at the
    /// end, another output, or hex in upper case.
    #[test]
    fn data_yaml_in_another_form_is_an_error() {
        let good = Input::new(&[1], &[2], &[3]).data_yaml(Answer::False);
        assert!(Input::parse_data_yaml(&good).is_ok());
        for bad in [
            good.replace("public_key", "pubkey"),
            good.replace(
                "  message: '0x02'\n  signature: '0x03'",
                "  signature: '0x03'\n  message: '0x02'",
            ),
            good.trim_end().to_string(),
            good.replace("false", "no"),
            good.replace("0x01", "0x0G"),
            good.replace("'0x01'", "0x01"),
            format!("{good}\n"),
        ] {
            assert!(Input::parse_data_yaml(&bad).is_err(), "{bad}");
        }
    }

    /// `cases.json` has every case with what `explain` finds in it.
    #[test]
    fn cases_json_has_what_explain_finds() {
        let vectors = sample();
        let json = Json::parse(&vectors.cases_json()).unwrap();
        let entries = json.get("cases").unwrap().as_array().unwrap();
        assert_eq!(entries.len(), vectors.cases().len());
        for (entry, case) in entries.iter().zip(vectors.cases()) {
            let text = |name| entry.get(name).and_then(Json::as_str);
            assert_eq!(text("path"), Some(case.path.as_str()));
            assert_eq!(text("suite"), Some(case.suite.as_str()));
            assert_eq!(text("family"), Some(case.family.as_str()));
            assert_eq!(text("key"), Some(case.kind.as_str()));
            assert_eq!(text("base"), case.base.as_deref());
            let explained = case.input.explain();
            let fails: Vec<_> = explained
                .fails
                .iter()
                .map(|check| Json::string(check.as_str()))
                .collect();
            assert_eq!(entry.get("fails"), Some(&Json::Array(fails)));
            let output = match case.input.verify() {
                Answer::True => Json::Bool(true),
                Answer::False => Json::Bool(false),
                Answer::Null => Json::Null,
            };
            assert_eq!(entry.get("output"), Some(&output));
        }
        let first = &entries[1];
        assert_eq!(first.get("leaf"), Some(&Json::Number(0xffff_ffff)));
        assert_eq!(first.get("fails"), Some(&Json::Array(vec![])));
        let last = entries.last().unwrap();
        assert_eq!(last.get("leaf"), Some(&Json::Null));
        assert_eq!(last.get("output"), Some(&Json::Null));
    }

    /// Two runs give the same bytes, and what is written is what a check reads back.
    #[test]
    fn two_runs_give_the_same_bytes() {
        let (first, second) = (sample().files(), sample().files());
        assert_eq!(first, second);
        // The 16 cases, and the list.
        assert_eq!(first.len(), 17);

        let (a, b) = (TempDir::new("runs-a"), TempDir::new("runs-b"));
        sample().write(&a.0);
        sample().write(&b.0);
        assert_eq!(owned_files(&a.0), first);
        assert_eq!(differences(&first, &b.0), Vec::<String>::new());
    }

    /// A check names each file that differs: one that changed, one that is missing, one that
    /// the generator doesn't write, and what has no writer at the top.
    #[test]
    fn differences_name_each_file() {
        let committed = TempDir::new("diff-committed");
        let vectors = sample();
        let written = vectors.files();
        vectors.write(&committed.0);
        fs::create_dir_all(committed.0.join("leanvm/xmss")).unwrap();
        fs::write(committed.0.join("SHA256SUMS"), "sums").unwrap();
        fs::write(committed.0.join("README.md"), "text").unwrap();
        assert_eq!(differences(&written, &committed.0), Vec::<String>::new());

        // A change that keeps the size of the file.
        let changed = committed.0.join("verify/valid/leaf_00000000/data.yaml");
        let text = fs::read_to_string(&changed).unwrap();
        assert!(text.contains("output: true"));
        fs::write(&changed, text.replace("output: true", "output: null")).unwrap();
        fs::remove_dir_all(committed.0.join("verify/codeword/sum_146")).unwrap();
        fs::create_dir_all(committed.0.join("verify/valid/extra")).unwrap();
        fs::write(committed.0.join("verify/valid/extra/data.yaml"), "").unwrap();
        fs::write(committed.0.join("leanxmss_pop.json"), "{}").unwrap();
        fs::write(committed.0.join("notes.txt"), "").unwrap();
        assert_eq!(
            differences(&written, &committed.0),
            [
                "verify/codeword/sum_146/data.yaml is missing",
                "verify/valid/leaf_00000000/data.yaml isn't what the generator writes",
                "leanxmss_pop.json isn't a file that the generator writes",
                "verify/valid/extra/data.yaml isn't a file that the generator writes",
                "notes.txt has no writer",
            ]
        );

        // Writing again puts back what the generator owns, and leaves the rest.
        vectors.write(&committed.0);
        assert_eq!(
            differences(&written, &committed.0),
            ["notes.txt has no writer"]
        );
        assert_eq!(
            fs::read_to_string(committed.0.join("SHA256SUMS")).unwrap(),
            "sums"
        );
        assert!(committed.0.join("leanvm/xmss").is_dir());
    }

    /// No one-time key of the sample signs two digests. A second digest at a leaf of a key is
    /// an error, the same digest again isn't, and neither is a change that no longer reaches
    /// the root.
    #[test]
    fn a_one_time_key_opens_one_digest() {
        assert_eq!(sample().opened_once(), Ok(()));

        let (param, leaf) = (build::drawn("openings parameter"), 3);
        let one_time = OneTimeKey::drawn("openings", &param, leaf);
        let path = build::drawn_path("openings");
        let key = one_time.key(&path);
        let root = one_time.root(&path);
        let message = labeled_message("openings message");
        // Signed by hand, since `sign` refuses the second digest.
        let signed = |sum| {
            let first = build::drawn("openings randomizer");
            let randomizer =
                build::search_randomizer(&param, &root, leaf, &message, &first, Pattern::sum(sum));
            let digest = leanvm::message_digest(&randomizer, &param, &root, leaf, &message);
            let digits = leanvm::digits(&digest);
            let signature = leanvm::Signature {
                leaf,
                randomizer,
                values: std::array::from_fn(|i| one_time.value(i, usize::from(digits[i]))),
                path,
            };
            Input::new(&key, &message, &signature.to_bytes())
        };
        let (codeword, other) = (signed(TARGET_SUM), signed(TARGET_SUM - 1));

        let mut openings = Openings::default();
        assert_eq!(openings.record("first", &codeword), Ok(()));
        assert_eq!(openings.record("again", &codeword), Ok(()));
        let mut changed = codeword.clone();
        changed.signature[leanvm::VALUES_AT] ^= 1;
        assert_eq!(openings.record("changed", &changed), Ok(()));
        let mut shorter = codeword.clone();
        shorter.signature.pop();
        assert_eq!(openings.record("shorter", &shorter), Ok(()));
        let error = openings.record("second", &other).unwrap_err();
        assert!(
            error.starts_with("second and first are signatures of two digests"),
            "{error}"
        );
        assert!(error.contains("leaf 0x00000003"), "{error}");
    }

    #[test]
    #[should_panic(expected = "has to verify")]
    fn a_case_that_is_meant_to_verify_has_to() {
        let mut vectors = Vectors::default();
        let input = Input::new(&[0; KEY_SIZE], &[0; MESSAGE_SIZE], &[0; SIGNATURE_SIZE]);
        vectors.add(Case::new(
            "valid",
            "zeros",
            "zeros",
            Kind::Built,
            Meant::Verifies,
            input,
        ));
    }

    #[test]
    #[should_panic(expected = "verify/root/zeros")]
    fn a_case_fails_the_checks_that_it_is_meant_to() {
        let mut vectors = Vectors::default();
        let input = Input::new(&[0; KEY_SIZE], &[0; MESSAGE_SIZE], &[0; SIGNATURE_SIZE]);
        let meant = Meant::Fails(vec![Check::Root]);
        vectors.add(Case::new(
            "root",
            "zeros",
            "zeros",
            Kind::Built,
            meant,
            input,
        ));
    }
}
