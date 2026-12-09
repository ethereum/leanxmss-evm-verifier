//! Signatures at consecutive leaves of one key, for the tests that run a verifier on all of
//! them.
//!
//! A window of leaves has a key of its own, pruned to the window, and each leaf signs a message
//! of its own. The signatures go to files of `FILE_LEAVES` of them, named `0.bin`, `1.bin` and
//! so on, in the order of the leaves. A file is the calldata of sys-asm's test wrapper for each
//! of its signatures, one after another: `key (36) ‖ message (36) ‖ signature (1894)`. So a
//! reader gets the leaves from the signatures, and needs nothing else to know the window.

use std::fs;
use std::path::Path;

use crate::bytes::{hex, labeled, labeled_message};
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

/// The key of a window, from a public seed. `name` gives another key than the default one, with
/// the same messages.
fn key_of(window: Window, name: Option<&str>) -> SecretKey {
    let label = match name {
        Some(name) => format!("sweep key {name}"),
        None => "sweep key".to_string(),
    };
    SecretKey::over(&labeled(&label), window.from..=window.last())
}

/// The files of a window, with `file_leaves` signatures in each, and the public key.
fn sign(window: Window, name: Option<&str>, file_leaves: usize) -> (Key, Vec<Vec<u8>>) {
    let leaves = window.leaves();
    let secret = key_of(window, name);
    let key = secret.public_key();
    let signed = leaves
        .chunks(file_leaves)
        .map(|file| {
            let inputs = parallel(file, |&leaf| {
                let message = labeled_message(&format!("sweep leaf {leaf}"));
                let signature = secret.sign(&message, leaf).to_bytes();
                [&key[..], &message, &signature].concat()
            });
            inputs.concat()
        })
        .collect();
    (key, signed)
}

/// Signs a window and writes its files to `dir`, in place of the `.bin` files that `dir` has.
/// So a window needs a directory of its own.
pub fn run(window: Window, name: Option<&str>, dir: &Path) -> Result<(), String> {
    let (key, files) = sign(window, name, FILE_LEAVES);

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
    fn windows() {
        assert!(Window::new(0, 0).is_err());
        assert!(Window::new(0, LEAVES).is_ok());
        assert!(Window::new(1, LEAVES).is_err());
        assert_eq!(Window::new(u32::MAX, 1).unwrap().leaves(), [u32::MAX]);
        assert!(Window::new(u32::MAX, 2).is_err());
        assert_eq!(Window::new(5, 3).unwrap().leaves(), [5, 6, 7]);
    }

    /// A window across the edge of a subtree of 2^10 leaves, which the signer hashes one at a
    /// time. Its signatures verify, at the leaves of the window in order. The last file has the
    /// leaves that are left.
    #[test]
    fn a_window_across_a_subtree() {
        let window = Window::new(1019, 11).unwrap();
        let (key, whole) = sign(window, None, 3);
        assert_eq!(whole.len(), 4);
        assert_eq!(whole[3].len(), 2 * INPUT_SIZE);
        assert_eq!(leaves_of(&key, &whole), window.leaves());

        // Another name gives another key, with the same messages.
        let (other, files) = sign(window, Some("other"), 3);
        assert_ne!(other, key);
        assert_eq!(leaves_of(&other, &files), window.leaves());
        let message = |file: &[u8]| file[KEY_SIZE..KEY_SIZE + MESSAGE_SIZE].to_vec();
        assert_eq!(message(&files[0]), message(&whole[0]));
    }

    /// The last leaves of the tree, where the end of the window is 2^32.
    #[test]
    fn a_window_at_the_end_of_the_tree() {
        let window = Window::new(u32::MAX - 2, 3).unwrap();
        let (key, files) = sign(window, None, FILE_LEAVES);
        assert_eq!(
            leaves_of(&key, &files),
            [u32::MAX - 2, u32::MAX - 1, u32::MAX]
        );
    }

    /// `run` writes the files of a window from `0.bin`, and replaces the ones of a run before.
    #[test]
    fn run_writes_the_files() {
        let dir = TempDir::new("sweep");
        fs::write(dir.0.join("7.bin"), "old").unwrap();
        fs::write(dir.0.join("notes.txt"), "kept").unwrap();
        let window = Window::new(0x8000_0000 - 2, 4).unwrap();
        run(window, None, &dir.0).unwrap();
        let mut names: Vec<_> = fs::read_dir(&dir.0)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, ["0.bin", "notes.txt"]);
        let file = fs::read(dir.0.join("0.bin")).unwrap();
        let (key, expected) = sign(window, None, FILE_LEAVES);
        assert_eq!(vec![file], expected);
        assert_eq!(leaves_of(&key, &expected), window.leaves());
    }
}
