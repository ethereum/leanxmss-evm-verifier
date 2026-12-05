//! The suites: every case of `vectors/`, one file per suite.

use std::path::Path;

use crate::case::Vectors;

mod from_leanvm;

/// Every case and every other file that the generator writes. leanVM's cases are read from
/// `vectors`, where `sync-vectors.sh` writes them.
pub fn all(vectors: &Path) -> Vectors {
    let mut all = Vectors::default();
    from_leanvm::add(&mut all, vectors);
    all
}
