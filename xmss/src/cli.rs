//! The arguments of the generator.

use std::path::PathBuf;

use crate::pop::ChainId;
use crate::sweep::{Part, Window};

pub const USAGE: &str = "\
usage: cargo run --release -- vectors [--check]
       cargo run --release -- pop [--chain-id <id>] [--proofs <n>] --out <file>
       cargo run --release -- sweep --from <leaf> --count <n> [--key <name>] [--part <i>/<n>] --out <directory>
       cargo run --release -- check <cases.json, directory of cases or .json of signatures>...";

/// The number of proofs that register in a file of `pop`, unless `--proofs` gives another.
const PROOFS: usize = 3;

#[derive(Debug, PartialEq, Eq)]
pub enum Command {
    /// Writes every committed vector, or with `check` fails unless the committed ones are what
    /// it would write.
    Vectors { check: bool },
    /// Writes the proofs of possession of a chain to a file.
    Pop {
        chain_id: ChainId,
        proofs: usize,
        out: PathBuf,
    },
    /// Writes signatures at consecutive leaves of one key to a directory.
    Sweep {
        window: Window,
        key: Option<String>,
        part: Part,
        out: PathBuf,
    },
    /// Runs leanVM's `verify` on committed files.
    Check { paths: Vec<PathBuf> },
}

/// A number in decimal, or in hex after `0x`.
fn number(text: &str) -> Option<u64> {
    match text.strip_prefix("0x") {
        Some(digits) => u64::from_str_radix(digits, 16).ok(),
        None => text.parse().ok(),
    }
}

/// The flags of a command, each with its value, in the order they were given. `allowed` has the
/// names that the command takes.
fn flags(words: &[String], allowed: &[&str]) -> Result<Vec<(String, String)>, String> {
    let mut flags: Vec<(String, String)> = Vec::new();
    for pair in words.chunks(2) {
        let [flag, value] = pair else {
            return Err(format!("{} needs a value", pair[0]));
        };
        if !allowed.contains(&flag.as_str()) {
            return Err(format!("unknown argument {flag}"));
        }
        if flags.iter().any(|(given, _)| given == flag) {
            return Err(format!("{flag} is given twice"));
        }
        flags.push((flag.clone(), value.clone()));
    }
    Ok(flags)
}

pub fn parse(words: &[String]) -> Result<Command, String> {
    let Some((command, rest)) = words.split_first() else {
        return Err("no command".to_string());
    };
    let value = |flags: &[(String, String)], name: &str| {
        flags
            .iter()
            .find(|(flag, _)| flag == name)
            .map(|(_, value)| value.clone())
    };
    match command.as_str() {
        "vectors" => match rest {
            [] => Ok(Command::Vectors { check: false }),
            [flag] if flag == "--check" => Ok(Command::Vectors { check: true }),
            _ => Err("vectors takes --check and nothing else".to_string()),
        },
        "pop" => {
            let flags = flags(rest, &["--chain-id", "--proofs", "--out"])?;
            let chain_id = match value(&flags, "--chain-id") {
                Some(text) => ChainId::parse(&text)?,
                None => ChainId::FORGE,
            };
            let proofs = match value(&flags, "--proofs") {
                Some(text) => text
                    .parse()
                    .ok()
                    .filter(|&proofs| proofs >= 1)
                    .ok_or("bad --proofs")?,
                None => PROOFS,
            };
            let out = value(&flags, "--out").ok_or("pop needs --out")?;
            Ok(Command::Pop {
                chain_id,
                proofs,
                out: PathBuf::from(out),
            })
        }
        "sweep" => {
            let flags = flags(rest, &["--from", "--count", "--key", "--part", "--out"])?;
            let from = value(&flags, "--from").ok_or("sweep needs --from")?;
            let from = number(&from)
                .and_then(|from| u32::try_from(from).ok())
                .ok_or("bad --from")?;
            let count = value(&flags, "--count").ok_or("sweep needs --count")?;
            let count = number(&count).ok_or("bad --count")?;
            let part = match value(&flags, "--part") {
                Some(text) => Part::parse(&text).ok_or("bad --part")?,
                None => Part::WHOLE,
            };
            let out = value(&flags, "--out").ok_or("sweep needs --out")?;
            Ok(Command::Sweep {
                window: Window::new(from, count)?,
                key: value(&flags, "--key"),
                part,
                out: PathBuf::from(out),
            })
        }
        "check" => match rest {
            [] => Err("check needs a path".to_string()),
            paths => Ok(Command::Check {
                paths: paths.iter().map(PathBuf::from).collect(),
            }),
        },
        _ => Err(format!("unknown command {command}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed(line: &str) -> Result<Command, String> {
        let words: Vec<String> = line.split_whitespace().map(str::to_string).collect();
        parse(&words)
    }

    #[test]
    fn commands() {
        assert_eq!(parsed("vectors"), Ok(Command::Vectors { check: false }));
        assert_eq!(
            parsed("vectors --check"),
            Ok(Command::Vectors { check: true })
        );
        assert_eq!(
            parsed("pop --out a.json"),
            Ok(Command::Pop {
                chain_id: ChainId::FORGE,
                proofs: 3,
                out: PathBuf::from("a.json"),
            })
        );
        assert_eq!(
            parsed("pop --chain-id 1 --proofs 17 --out a.json"),
            Ok(Command::Pop {
                chain_id: ChainId::from_u64(1),
                proofs: 17,
                out: PathBuf::from("a.json"),
            })
        );
        assert_eq!(
            parsed("pop --out a.json --chain-id 0x7a69"),
            parsed("pop --chain-id 31337 --out a.json")
        );
        assert_eq!(
            parsed("sweep --from 0 --count 4096 --out dir"),
            Ok(Command::Sweep {
                window: Window::new(0, 4096).unwrap(),
                key: None,
                part: Part::WHOLE,
                out: PathBuf::from("dir"),
            })
        );
        assert_eq!(
            parsed("sweep --from 0xfffff000 --count 0x1000 --key b --part 3/8 --out dir"),
            Ok(Command::Sweep {
                window: Window::new(0xffff_f000, 4096).unwrap(),
                key: Some("b".to_string()),
                part: Part::parse("3/8").unwrap(),
                out: PathBuf::from("dir"),
            })
        );
        assert_eq!(
            parsed("check a/cases.json b c.json"),
            Ok(Command::Check {
                paths: ["a/cases.json", "b", "c.json"].map(PathBuf::from).to_vec(),
            })
        );
    }

    #[test]
    fn what_is_not_a_command_is_an_error() {
        for line in [
            "",
            "sign",
            "--check",
            "vectors --chek",
            "vectors --check --check",
            "pop",
            "pop --out",
            "pop --out a --out b",
            "pop --proofs 0 --out a",
            "pop --proofs x --out a",
            "pop --chain-id x --out a",
            "pop --reserved 1 --out a",
            "sweep --from 0 --count 4096",
            "sweep --from 0 --out dir",
            "sweep --count 1 --out dir",
            "sweep --from 0 --count 0 --out dir",
            "sweep --from 0x100000000 --count 1 --out dir",
            "sweep --from 0xffffffff --count 2 --out dir",
            "sweep --from 0 --count 1 --part 9/8 --out dir",
            "sweep --from -1 --count 1 --out dir",
            "check",
        ] {
            assert!(parsed(line).is_err(), "{line:?}");
        }
    }
}
