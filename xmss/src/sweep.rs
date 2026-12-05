//! Signatures at consecutive leaves of one key, for the tests that run a verifier on all of
//! them.
//!
//! A window of leaves has a key of its own, pruned to the window, and each leaf signs a message
//! of its own. The signatures go to files of `FILE_LEAVES` of them, named `0.bin`, `1.bin` and
//! so on, in the order of the leaves. A file is the calldata of sys-asm's test wrapper for each
//! of its signatures, one after another: `key (32) ‖ message (32) ‖ signature (1556)`. So a
//! reader gets the leaves from the signatures, and needs nothing else to know the window.
//!
//! A part is some of the files of a window, so that the parts can be signed on different
//! machines. Every part builds the key over the whole window, since the public parameter of a
//! pruned key depends on its range. A part numbers its files from 0, so its directory reads as
//! a window of its own, and the files of the parts, in order, are the files of the window.

use std::fs;
use std::ops::Range;
use std::path::Path;

use crate::bytes::{hex, labeled};
use crate::leanvm::{KEY_SIZE, Key, LEAVES, LeafIndex, MESSAGE_SIZE, SIGNATURE_SIZE, SecretKey};
use crate::threads::parallel;

/// How many signatures a file has.
pub const FILE_LEAVES: usize = 256;

/// The bytes of a signature in a file, with its key and its message before it.
pub const INPUT_SIZE: usize = KEY_SIZE + MESSAGE_SIZE + SIGNATURE_SIZE;

/// `count` consecutive leaves, from `from`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    from: LeafIndex,
    count: u64,
}

impl Window {
    /// The end is computed in 64 bits, since a window can end at the last leaf.
    pub fn new(from: LeafIndex, count: u64) -> Result<Self, String> {
        if count == 0 {
            return Err("a window has a leaf".to_string());
        }
        if u64::from(from) + count > LEAVES {
            return Err(format!("the tree has no {count} leaves from {from}"));
        }
        Ok(Self { from, count })
    }

    fn last(self) -> LeafIndex {
        (u64::from(self.from) + self.count - 1) as LeafIndex
    }

    fn leaves(self) -> Vec<LeafIndex> {
        (self.from..=self.last()).collect()
    }
}

/// The `part`-th of `parts` parts of the files of a window, from 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    part: usize,
    parts: usize,
}

impl Part {
    /// The whole window.
    pub const WHOLE: Self = Self { part: 1, parts: 1 };

    /// The part that `<i>/<n>` names.
    pub fn parse(text: &str) -> Option<Self> {
        let (part, parts) = text.split_once('/')?;
        let (part, parts) = (part.parse().ok()?, parts.parse().ok()?);
        (1..=parts).contains(&part).then_some(Self { part, parts })
    }

    /// Its files, of `files` in all. The parts are one after another and together have every
    /// file.
    fn files(self, files: usize) -> Range<usize> {
        (self.part - 1) * files / self.parts..self.part * files / self.parts
    }
}

/// The key of a window, from a public seed. `name` gives another key than the default one, with
/// the same messages.
fn key_of(window: Window, name: Option<&str>) -> SecretKey {
    let label = match name {
        Some(name) => format!("sweep key {name}"),
        None => "sweep key".to_string(),
    };
    SecretKey::over(&labeled(&label), window.from..=window.last())
}

/// The files of a part of a window, with `file_leaves` signatures in each, and the public key.
fn sign(
    window: Window,
    name: Option<&str>,
    part: Part,
    file_leaves: usize,
) -> Result<(Key, Vec<Vec<u8>>), String> {
    let leaves = window.leaves();
    let files: Vec<&[LeafIndex]> = leaves.chunks(file_leaves).collect();
    if part.parts > files.len() {
        return Err(format!(
            "--part has more parts than the {} files",
            files.len()
        ));
    }
    let secret = key_of(window, name);
    let key = secret.public_key();
    let signed = files[part.files(files.len())]
        .iter()
        .map(|file| {
            let inputs = parallel(file, |&leaf| {
                let message = labeled(&format!("sweep leaf {leaf}"));
                let signature = secret.sign(&message, leaf).to_bytes();
                [&key[..], &message, &signature].concat()
            });
            inputs.concat()
        })
        .collect();
    Ok((key, signed))
}

/// Signs a part of a window and writes its files to `dir`, in place of the `.bin` files that
/// `dir` has. So a part needs a directory of its own.
pub fn run(window: Window, name: Option<&str>, part: Part, dir: &Path) -> Result<(), String> {
    let (key, files) = sign(window, name, part, FILE_LEAVES)?;

    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "bin") {
            fs::remove_file(path).unwrap();
        }
    }
    for (i, file) in files.iter().enumerate() {
        fs::write(dir.join(format!("{i}.bin")), file).unwrap();
    }

    let leaf_at = |input: &[u8]| {
        let at = KEY_SIZE + MESSAGE_SIZE;
        LeafIndex::from_le_bytes(input[at..at + 4].try_into().unwrap())
    };
    let (first, last) = (files.first().unwrap(), files.last().unwrap());
    println!(
        "wrote the signatures at the leaves {} to {} of the key {} to {}",
        leaf_at(first),
        leaf_at(&last[last.len() - INPUT_SIZE..]),
        hex(&key),
        dir.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::case::tests::TempDir;
    use crate::explain::agrees;

    /// The leaf of each signature of some files, after checking that it verifies under `key`
    /// for the message next to it.
    fn leaves_of(key: &Key, files: &[Vec<u8>]) -> Vec<LeafIndex> {
        files
            .iter()
            .flat_map(|file| {
                assert_eq!(file.len() % INPUT_SIZE, 0);
                file.chunks(INPUT_SIZE)
            })
            .map(|input| {
                let (input_key, rest) = input.split_at(KEY_SIZE);
                let (message, signature) = rest.split_at(MESSAGE_SIZE);
                assert_eq!(input_key, key);
                assert_eq!(agrees(input_key, message, signature).fails, []);
                LeafIndex::from_le_bytes(signature[..4].try_into().unwrap())
            })
            .collect()
    }

    #[test]
    fn windows_and_parts() {
        assert!(Window::new(0, 0).is_err());
        assert!(Window::new(0, LEAVES).is_ok());
        assert!(Window::new(1, LEAVES).is_err());
        assert_eq!(Window::new(u32::MAX, 1).unwrap().leaves(), [u32::MAX]);
        assert!(Window::new(u32::MAX, 2).is_err());
        assert_eq!(Window::new(5, 3).unwrap().leaves(), [5, 6, 7]);

        assert_eq!(Part::parse("1/1"), Some(Part::WHOLE));
        for bad in ["0/8", "9/8", "1/0", "1", "/", "a/b", "1/2/3"] {
            assert_eq!(Part::parse(bad), None, "{bad}");
        }
        // The parts of 10 files in 4 are one after another, and have every file.
        let files: Vec<_> = (1..=4)
            .map(|part| Part { part, parts: 4 }.files(10))
            .collect();
        assert_eq!(files, [0..2, 2..5, 5..7, 7..10]);
    }

    /// A window across the edge of a subtree of 2^10 leaves, which the signer hashes one at a
    /// time. Its signatures verify, at the leaves of the window in order, and the files of its
    /// parts are the files of the window. The last file has the leaves that are left.
    #[test]
    fn a_window_in_parts_is_the_window() {
        let window = Window::new(1019, 11).unwrap();
        let (key, whole) = sign(window, None, Part::WHOLE, 3).unwrap();
        assert_eq!(whole.len(), 4);
        assert_eq!(whole[3].len(), 2 * INPUT_SIZE);
        assert_eq!(leaves_of(&key, &whole), window.leaves());

        for parts in [2, 4] {
            let mut files = Vec::new();
            for part in 1..=parts {
                let (part_key, part_files) = sign(window, None, Part { part, parts }, 3).unwrap();
                assert_eq!(part_key, key);
                files.extend(part_files);
            }
            assert_eq!(files, whole, "{parts} parts");
        }
        assert!(sign(window, None, Part { part: 1, parts: 5 }, 3).is_err());

        // Another name gives another key, with the same messages.
        let (other, files) = sign(window, Some("other"), Part::WHOLE, 3).unwrap();
        assert_ne!(other, key);
        assert_eq!(leaves_of(&other, &files), window.leaves());
        let message = |file: &[u8]| file[KEY_SIZE..KEY_SIZE + MESSAGE_SIZE].to_vec();
        assert_eq!(message(&files[0]), message(&whole[0]));
    }

    /// The last leaves of the tree, where the end of the window is 2^32.
    #[test]
    fn a_window_at_the_end_of_the_tree() {
        let window = Window::new(u32::MAX - 2, 3).unwrap();
        let (key, files) = sign(window, None, Part::WHOLE, FILE_LEAVES).unwrap();
        assert_eq!(
            leaves_of(&key, &files),
            [u32::MAX - 2, u32::MAX - 1, u32::MAX]
        );
    }

    /// `run` writes the files of a part from `0.bin`, and replaces the ones of a run before.
    #[test]
    fn run_writes_the_files() {
        let dir = TempDir::new("sweep");
        fs::write(dir.0.join("7.bin"), "old").unwrap();
        fs::write(dir.0.join("notes.txt"), "kept").unwrap();
        let window = Window::new(0x8000_0000 - 2, 4).unwrap();
        run(window, None, Part::WHOLE, &dir.0).unwrap();
        let mut names: Vec<_> = fs::read_dir(&dir.0)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, ["0.bin", "notes.txt"]);
        let file = fs::read(dir.0.join("0.bin")).unwrap();
        let (key, expected) = sign(window, None, Part::WHOLE, FILE_LEAVES).unwrap();
        assert_eq!(vec![file], expected);
        assert_eq!(leaves_of(&key, &expected), window.leaves());
    }
}
