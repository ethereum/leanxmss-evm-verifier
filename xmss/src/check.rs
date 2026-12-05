//! leanVM's `verify` on committed files: the cases of a `cases.json`, the cases of a directory,
//! and the signatures of a file like `leanxmss_pop.json`.
//!
//! `vectors --check` says that the files are the ones that the generator writes. This reads them
//! as another reader would, with no code of the writer, and runs leanVM on what it finds.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use crate::case::{Input, Openings, opened_by_leanvm};
use crate::json::Json;
use crate::leanvm::Answer;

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

/// Runs the signatures of a file. Every object that has a `signature`, at any depth, has an
/// `xmssPubkey`, a `message` and `verifies`, and leanVM's answer has to be the one that
/// `verifies` says.
fn check_signatures(file: &Path, json: &Json) -> Result<usize, String> {
    let mut objects = Vec::new();
    json.walk(&mut |value| {
        if value.get("signature").is_some() {
            objects.push(value);
        }
    });
    if objects.is_empty() {
        return Err("no signatures".to_string());
    }

    let mut wrong = 0;
    for (index, object) in objects.iter().enumerate() {
        let bytes = |name: &str| {
            let value = object.get(name).and_then(Json::as_bytes);
            value.ok_or(format!("signature {index} has no {name} in hex"))
        };
        let input = Input::new(
            &bytes("xmssPubkey")?,
            &bytes("message")?,
            &bytes("signature")?,
        );
        let verifies = object
            .get("verifies")
            .and_then(Json::as_bool)
            .ok_or(format!("signature {index} doesn't say whether it verifies"))?;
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
    println!("{}: {} signatures", file.display(), objects.len());
    Ok(wrong)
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
