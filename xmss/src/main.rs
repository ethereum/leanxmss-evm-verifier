//! Writes and checks the leanXMSS vectors of `vectors/`, with leanVM's implementation of the
//! scheme. Run with `--release`.
//!
//!     cargo run --release -- vectors
//!
//! writes every vector that the generator owns: the cases of `verify/`, and `cases.json`, the
//! list of every case with what a verification finds in it. leanVM's own cases are written by
//! `sync-vectors.sh`, and the list has them too. With `--check` it writes nothing in `vectors/`,
//! and fails unless the committed files are the ones that it would write. CI runs that, so
//! nobody edits a vector by hand.
//!
//!     cargo run --release -- pop [--chain-id <id>] [--proofs <n>] --out <file>
//!
//! writes proofs of possession for a chain, which is 31337 unless `--chain-id` gives another,
//! in decimal or in hex. A proof signs the chain ID, so tests that run on another chain, such
//! as the execution-specs tests on chain 1, need a file of their own. `--proofs` sets how many
//! proofs that register it has.
//!
//!     cargo run --release -- sweep --from <leaf> --count <n> [--key <name>] [--part <i>/<n>] --out <directory>
//!
//! writes a signature at each of `n` consecutive leaves of one key, for the tests that run a
//! verifier on all of them. They aren't committed. `--key` names another key than the default
//! one. `--part` signs only the `i`-th of `n` parts of the window, so that the parts can be
//! signed on different machines. `contracts/scripts/sweep.sh` runs it and then the test.
//!
//!     cargo run --release -- check ../vectors/cases.json
//!
//! writes nothing. It reads lists of cases, directories of cases and files of signatures, and
//! fails unless leanVM's `verify` gives the output of each case and the answer that each
//! signature says.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicUsize, Ordering};

// The suites of our own cases come next. Until then the tests are what uses `build`, and what
// `case` has for a case that the generator writes.
#[allow(dead_code)]
mod build;
mod bytes;
#[allow(dead_code)]
mod case;
mod check;
mod cli;
mod explain;
mod fixtures;
mod json;
mod leanvm;
mod pop;
mod suites;
mod sweep;
mod threads;

use cli::Command;

fn main() {
    let words: Vec<String> = env::args().skip(1).collect();
    let command = cli::parse(&words).unwrap_or_else(|error| {
        eprintln!("error: {error}");
        eprintln!("{}", cli::USAGE);
        process::exit(2);
    });
    if let Err(error) = run(command) {
        eprintln!("error: {error}");
        process::exit(1);
    }
}

fn run(command: Command) -> Result<(), String> {
    match command {
        Command::Vectors { check } => vectors(&vectors_dir(), check),
        Command::Pop {
            chain_id,
            proofs,
            out,
        } => {
            if let Some(dir) = out.parent().filter(|dir| !dir.as_os_str().is_empty()) {
                fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            }
            fs::write(&out, pop::file(&chain_id, proofs))
                .map_err(|e| format!("{}: {e}", out.display()))?;
            println!(
                "wrote {proofs} proofs for the chain {} to {}",
                chain_id.to_hex(),
                out.display()
            );
            Ok(())
        }
        Command::Sweep {
            window,
            key,
            part,
            out,
        } => sweep::run(window, key.as_deref(), part, &out),
        Command::Check { paths } => match check::check(&paths)? {
            0 => Ok(()),
            wrong => Err(format!(
                "leanVM's verify gives another answer than expected {wrong} times"
            )),
        },
    }
}

/// `vectors/`, at the root of the repository.
pub fn vectors_dir() -> PathBuf {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../vectors");
    dir.canonicalize().unwrap_or(dir)
}

/// Writes the vectors to `dir`. With `check`, it writes them to a temporary directory, and
/// fails unless `dir` has the same files.
///
/// Either way it fails if a one-time key signs two digests over what it writes. With `check`
/// the committed files are the written ones, so that holds for them too.
fn vectors(dir: &Path, check: bool) -> Result<(), String> {
    // The fixtures are checked on every run, before a suite uses one.
    fixtures::two_layer();
    let vectors = suites::all(dir);
    vectors.opened_once()?;
    let (cases, files) = (vectors.cases().len(), vectors.files().len());

    if !check {
        vectors.write(dir);
        println!(
            "wrote {files} files to {}, for {cases} cases",
            dir.display()
        );
        return Ok(());
    }

    // A directory that no other check has, in this process or in another.
    static CHECKS: AtomicUsize = AtomicUsize::new(0);
    let check = CHECKS.fetch_add(1, Ordering::Relaxed);
    let written = env::temp_dir().join(format!("leanxmss-vectors-{}-{check}", process::id()));
    vectors.write(&written);
    let differences = case::differences(&written, dir);
    fs::remove_dir_all(&written).map_err(|e| format!("{}: {e}", written.display()))?;
    for line in &differences {
        println!("{line}");
    }
    match differences.len() {
        0 => {
            println!(
                "{} has the {files} files that the generator writes, for {cases} cases",
                dir.display()
            );
            Ok(())
        }
        count => Err(format!(
            "{count} files of {} aren't what the generator writes: run `cargo run --release -- \
             vectors`",
            dir.display()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::case::tests::TempDir;

    /// A copy of leanVM's cases, which the generator reads from the directory that it writes
    /// to.
    fn with_leanvms_cases(name: &str) -> TempDir {
        fn copy(from: &Path, to: &Path) {
            fs::create_dir_all(to).unwrap();
            for entry in fs::read_dir(from).unwrap() {
                let entry = entry.unwrap();
                match entry.path().is_dir() {
                    true => copy(&entry.path(), &to.join(entry.file_name())),
                    false => drop(fs::copy(entry.path(), to.join(entry.file_name())).unwrap()),
                }
            }
        }
        let dir = TempDir::new(name);
        copy(&vectors_dir().join("leanvm"), &dir.0.join("leanvm"));
        dir
    }

    /// The committed vectors are the ones that the generator writes.
    #[test]
    fn the_committed_vectors_are_the_written_ones() {
        assert_eq!(vectors(&vectors_dir(), true), Ok(()));
    }

    /// A check fails before the vectors are written, passes after, and fails again when a
    /// file of the generator changes. It leaves leanVM's files as they were.
    #[test]
    fn a_check_follows_what_is_written() {
        let dir = with_leanvms_cases("vectors");
        assert!(vectors(&dir.0, true).unwrap_err().starts_with("1 files"));
        assert_eq!(vectors(&dir.0, false), Ok(()));
        assert_eq!(vectors(&dir.0, true), Ok(()));

        let list = dir.0.join(case::CASES_JSON);
        let text = fs::read_to_string(&list).unwrap();
        assert_eq!(
            text,
            fs::read_to_string(vectors_dir().join(case::CASES_JSON)).unwrap()
        );
        fs::write(
            &list,
            text.replace("\"key\": \"full\"", "\"key\": \"pruned\""),
        )
        .unwrap();
        assert!(vectors(&dir.0, true).is_err());
        assert_eq!(vectors(&dir.0, false), Ok(()));
        assert_eq!(fs::read_to_string(&list).unwrap(), text);

        let valid = "leanvm/xmss/verify/verify_valid/data.yaml";
        assert_eq!(
            fs::read(dir.0.join(valid)).unwrap(),
            fs::read(vectors_dir().join(valid)).unwrap()
        );
    }

    /// A case of leanVM that the generator has no name for stops it.
    #[test]
    #[should_panic(expected = "the cases of leanvm/xmss/verify")]
    fn a_new_case_of_leanvm_needs_a_name() {
        let dir = with_leanvms_cases("vectors-new-case");
        let verify = dir.0.join("leanvm/xmss/verify");
        fs::create_dir(verify.join("verify_reject_new")).unwrap();
        fs::copy(
            verify.join("verify_valid/data.yaml"),
            verify.join("verify_reject_new/data.yaml"),
        )
        .unwrap();
        let _ = vectors(&dir.0, true);
    }
}
