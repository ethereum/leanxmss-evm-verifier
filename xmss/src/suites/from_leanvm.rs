//! leanVM's 12 cases, which `sync-vectors.sh` writes from leanVM's two files: its test
//! signature, which verifies under a full key, and the 11 changes of it, which don't.
//!
//! The generator doesn't write them. It lists them in `cases.json`, at their path under
//! `leanvm/`, with what `explain` finds in each one. Their `format.md` says what each one
//! changes.

use std::fs;
use std::path::Path;

use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check::{self, Codeword, Root};
use crate::leanvm::Answer;
use crate::suites::Base;

/// Where the cases are, from `vectors/`.
const DIR: &str = "leanvm/xmss/verify";

/// The leaf of leanVM's test signature.
const LEAF: u32 = 0xa5c3_7e19;

/// The changes of leanVM's test signature, in the order of leanVM's file, with their family and
/// the checks that each one fails.
///
/// The changes of a chain value or of a sibling keep the digest, so they fail the root alone.
/// The other five (including `root`, since the message digest binds `root`) change what the
/// digest hashes, so they fail both checks. The two `digit_sum` cases fail the codeword alone,
/// since leanVM built them so.
const REJECTS: [(&str, &str, &[Check]); 11] = [
    ("leaf_index", "changed_byte", &[Codeword, Root]),
    ("randomizer", "changed_byte", &[Codeword, Root]),
    ("first_chain_value", "changed_byte", &[Root]),
    ("last_chain_value", "changed_byte", &[Root]),
    ("first_path_node", "changed_byte", &[Root]),
    ("last_path_node", "changed_byte", &[Root]),
    ("root", "changed_byte", &[Codeword, Root]),
    ("public_param", "changed_byte", &[Codeword, Root]),
    ("message", "changed_byte", &[Codeword, Root]),
    ("digit_sum_146", "digit_sum", &[Codeword]),
    ("digit_sum_148", "digit_sum", &[Codeword]),
];

/// The case of leanVM with this name, read from its `data.yaml`. Its output there has to be the
/// one that the case is meant to have.
fn case(vectors: &Path, name: &str, family: &str, meant: Meant) -> Case {
    let path = format!("{DIR}/{name}");
    let file = vectors.join(&path).join("data.yaml");
    let text = fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let (input, output) =
        Input::parse_data_yaml(&text).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    assert_eq!(
        output == Answer::True,
        meant == Meant::Verifies,
        "the output of {path}"
    );
    Case {
        path,
        suite: "leanvm".to_string(),
        family: family.to_string(),
        input,
        kind: Kind::Full,
        meant,
        base: None,
        written: false,
    }
}

/// Adds leanVM's cases, and returns its test signature. It stops if the directory has a case
/// that isn't one of the 12, so a case that leanVM adds has to get a name and its checks here.
pub fn add(vectors: &mut Vectors, dir: &Path) -> Base {
    let valid = case(dir, "verify_valid", "valid", Meant::Verifies);
    assert_eq!(valid.input.explain().leaf, Some(LEAF));
    vectors.add(valid.clone());
    for (name, family, fails) in REJECTS {
        let reject = case(
            dir,
            &format!("verify_reject_{name}"),
            family,
            Meant::Fails(fails.to_vec()),
        );
        vectors.add(reject.based_on(&valid));
    }

    let mut names: Vec<_> = fs::read_dir(dir.join(DIR))
        .unwrap()
        .map(|entry| entry.unwrap())
        .filter(|entry| entry.path().is_dir())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    let mut listed: Vec<_> = vectors
        .cases()
        .iter()
        .filter(|case| case.suite == "leanvm")
        .map(|case| case.path.rsplit('/').next().unwrap().to_string())
        .collect();
    listed.sort();
    assert_eq!(names, listed, "the cases of {DIR}");
    Base::of(valid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::Json;
    use crate::leanvm::{self, PATH_AT, RANDOMIZER_AT, SIGNATURE_SIZE, VALUES_AT};
    use crate::vectors_dir;

    fn cases() -> Vectors {
        let mut vectors = Vectors::default();
        add(&mut vectors, &vectors_dir());
        vectors
    }

    /// What `cases.json` says of leanVM's cases: their paths, their leaf, a full key, and the
    /// checks that each one fails.
    #[test]
    fn the_entries_of_leanvms_cases() {
        let vectors = cases();
        let json = Json::parse(&vectors.cases_json()).unwrap();
        let entries = json.get("cases").unwrap().as_array().unwrap();
        assert_eq!(entries.len(), 12);
        let text =
            |entry: &Json, name: &str| entry.get(name).unwrap().as_str().unwrap().to_string();

        let valid = &entries[0];
        assert_eq!(text(valid, "path"), "leanvm/xmss/verify/verify_valid");
        assert_eq!(text(valid, "family"), "valid");
        assert_eq!(valid.get("output"), Some(&Json::Bool(true)));
        assert_eq!(valid.get("fails"), Some(&Json::Array(vec![])));
        assert_eq!(valid.get("base"), None);

        for (entry, (name, family, fails)) in entries[1..].iter().zip(REJECTS) {
            assert_eq!(
                text(entry, "path"),
                format!("leanvm/xmss/verify/verify_reject_{name}")
            );
            assert_eq!(text(entry, "family"), family);
            assert_eq!(text(entry, "base"), "leanvm/xmss/verify/verify_valid");
            assert_eq!(entry.get("output"), Some(&Json::Bool(false)));
            let fails: Vec<_> = fails
                .iter()
                .map(|check| Json::string(check.as_str()))
                .collect();
            assert_eq!(entry.get("fails"), Some(&Json::Array(fails)));
        }
        for entry in entries {
            assert_eq!(text(entry, "suite"), "leanvm");
            assert_eq!(text(entry, "key"), "full");
            let changed = text(entry, "path").ends_with("leaf_index");
            let leaf = if changed { LEAF ^ 1 } else { LEAF };
            assert_eq!(entry.get("leaf"), Some(&Json::Number(leaf.into())));
        }
    }

    /// Each reject differs from leanVM's test signature in what its name says and in nothing
    /// else. A changed byte is one byte of that part. A `digit_sum` case has the key, the
    /// message, the leaf and the path of the test signature, with a digest of its sum.
    #[test]
    fn the_rejects_change_what_their_name_says() {
        let vectors = cases();
        let valid = &vectors.cases()[0].input;
        let whole = |input: &Input| [&input.key[..], &input.message, &input.signature].concat();
        // Where each part is in key ‖ message ‖ signature (36 + 36 + 1894).
        let sig = leanvm::KEY_SIZE + leanvm::MESSAGE_SIZE;
        let at = |part: &str| match part {
            "root" => 0..leanvm::N,
            "public_param" => leanvm::N..leanvm::KEY_SIZE,
            "message" => leanvm::KEY_SIZE..sig,
            "leaf_index" => sig..sig + RANDOMIZER_AT,
            "randomizer" => sig + RANDOMIZER_AT..sig + VALUES_AT,
            "first_chain_value" => sig + VALUES_AT..sig + VALUES_AT + leanvm::N,
            "last_chain_value" => sig + PATH_AT - leanvm::N..sig + PATH_AT,
            "first_path_node" => sig + PATH_AT..sig + PATH_AT + leanvm::N,
            "last_path_node" => sig + SIGNATURE_SIZE - leanvm::N..sig + SIGNATURE_SIZE,
            _ => panic!("{part}"),
        };
        for (case, (name, family, _)) in vectors.cases()[1..].iter().zip(REJECTS) {
            let (known, changed) = (whole(valid), whole(&case.input));
            let differ: Vec<_> = (0..known.len())
                .filter(|&i| known[i] != changed[i])
                .collect();
            if family == "changed_byte" {
                assert_eq!(differ.len(), 1, "{name}");
                assert!(
                    at(name).contains(&differ[0]),
                    "{name} changes byte {}",
                    differ[0]
                );
            } else {
                let values = sig + RANDOMIZER_AT..sig + PATH_AT;
                assert!(differ.iter().all(|i| values.contains(i)), "{name}");
                let trace = case.input.explain().trace.unwrap();
                assert_eq!(format!("digit_sum_{}", trace.sum), name);
                assert_eq!(
                    trace.reached(),
                    leanvm::root_of(&valid.key[..].try_into().unwrap())
                );
            }
        }
    }

    /// leanVM's test key signs three digests at its leaf: the one of the test signature and
    /// the ones of the two `digit_sum` cases. Without the exception for those two, the check of
    /// the one-time keys finds them, so it does see a key that signs two digests.
    #[test]
    fn leanvms_key_signs_three_digests() {
        let vectors = cases();
        assert_eq!(vectors.opened_once(), Ok(()));
        let mut openings = crate::case::Openings::default();
        let results: Vec<_> = vectors
            .cases()
            .iter()
            .map(|case| openings.record(&case.path, &case.input).is_ok())
            .collect();
        let expected: Vec<_> = REJECTS
            .iter()
            .map(|(_, family, _)| *family != "digit_sum")
            .collect();
        assert_eq!(results[1..], expected);
        assert!(results[0]);
    }
}
