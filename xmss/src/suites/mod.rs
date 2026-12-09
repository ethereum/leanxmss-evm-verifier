//! The suites: every case of `vectors/`, one file per suite, with the `format.md` of each.
//!
//! `valid` has the signatures that verify. The other suites of ours have inputs that are
//! rejected, and each is named after the check that it is for. Most of their cases are a change
//! of a case of `valid`, which is their `base` in `cases.json`. `full_key` has what can be
//! signed under leanVM's test key, and leanVM's own 12 cases stay where `sync-vectors.sh` writes
//! them.

use std::path::Path;

use crate::case::{Case, Input, Meant, Vectors};
use crate::explain::{self, Trace};
use crate::json::Json;
use crate::leanvm::{
    self, Digest, Key, LeafIndex, Message, PublicParam, SIGNATURE_SIZE, Signature,
};
use crate::pop::{self, ChainId};
use crate::trace;

mod codeword;
mod degenerate;
mod from_leanvm;
mod full_key;
mod leaf_index;
mod length;
mod root;
mod tampered;
mod transplant;
mod valid;

#[cfg(test)]
pub mod tests;

/// The proofs that register in the committed `leanxmss_pop.json`.
const POP_PROOFS: usize = 3;

/// The file of proofs of possession, at the top of `vectors/`.
pub const POP_JSON: &str = "leanxmss_pop.json";

/// A signature with its key and its message, each of its size.
#[derive(Clone, Debug)]
pub struct Signed {
    pub key: Key,
    pub message: Message,
    pub signature: Signature,
}

impl Signed {
    /// The three fields of an input, which have to have their sizes.
    pub fn of(input: &Input) -> Self {
        let signature: &[u8; SIGNATURE_SIZE] = input.signature[..].try_into().unwrap();
        Self {
            key: input.key[..].try_into().unwrap(),
            message: input.message[..].try_into().unwrap(),
            signature: Signature::from_bytes(signature),
        }
    }

    pub fn input(&self) -> Input {
        Input::new(&self.key, &self.message, &self.signature.to_bytes())
    }

    pub fn root(&self) -> Digest {
        leanvm::root_of(&self.key)
    }

    pub fn param(&self) -> PublicParam {
        leanvm::param_of(&self.key)
    }

    pub fn leaf(&self) -> LeafIndex {
        self.signature.leaf
    }

    /// What a verification of the signature computes.
    pub fn trace(&self) -> Trace {
        explain::walk(&self.key, &self.message, &self.signature)
    }
}

/// A case that verifies, with the parts of its input. The other suites change it.
#[derive(Clone, Debug)]
pub struct Base {
    pub case: Case,
    pub signed: Signed,
}

impl Base {
    pub fn of(case: Case) -> Self {
        let signed = Signed::of(&case.input);
        Self { case, signed }
    }

    /// The name of the case, which is the last part of its path.
    pub fn name(&self) -> &str {
        self.case.path.rsplit('/').next().unwrap()
    }

    /// The input with a change to the parts of its signature.
    pub fn with_signature(&self, change: impl FnOnce(&mut Signature)) -> Input {
        let mut signed = self.signed.clone();
        change(&mut signed.signature);
        signed.input()
    }

    /// The input with a change to its key.
    pub fn with_key(&self, change: impl FnOnce(&mut Key)) -> Input {
        let mut signed = self.signed.clone();
        change(&mut signed.key);
        signed.input()
    }

    /// The input with a change to its message.
    pub fn with_message(&self, change: impl FnOnce(&mut Message)) -> Input {
        let mut signed = self.signed.clone();
        change(&mut signed.message);
        signed.input()
    }

    /// A case of `suite` that is this one with another input. It has the kind of key of this
    /// one: the kind says how the signature was made, and a change makes none.
    pub fn changed(
        &self,
        suite: &str,
        family: &str,
        name: &str,
        meant: Meant,
        input: Input,
    ) -> Case {
        Case::new(suite, family, name, self.case.kind, meant, input).based_on(&self.case)
    }
}

/// The two bits that the cases with one changed bit change in a part: the low bit of its first
/// byte and the high bit of its last byte. With the name that a case has for each.
pub const ENDS: [(&str, bool); 2] = [("first_byte", false), ("last_byte", true)];

/// Changes one bit of `bytes`: the high bit of its last byte, or the low bit of its first byte.
pub fn flip_end(bytes: &mut [u8], last: bool) {
    match last {
        false => bytes[0] ^= 0x01,
        true => *bytes.last_mut().unwrap() ^= 0x80,
    }
}

/// Every case and every other file that the generator writes. leanVM's cases are read from
/// `vectors`, where `sync-vectors.sh` writes them.
pub fn all(vectors: &Path) -> Vectors {
    let mut all = Vectors::default();
    let leanvms = from_leanvm::add(&mut all, vectors);
    let valid = valid::add(&mut all);
    leaf_index::add(&mut all, &valid);
    codeword::add(&mut all);
    tampered::add(&mut all, &valid);
    transplant::add(&mut all, &valid);
    root::add(&mut all, &valid);
    length::add(&mut all, &valid);
    degenerate::add(&mut all);
    full_key::add(&mut all, &leanvms);
    all.group_families();

    for (suite, text) in FORMATS {
        all.add_file(
            &format!("verify/{suite}/format.md"),
            text.as_bytes().to_vec(),
        );
    }
    for case in [
        &valid.get("leaf_00000000").case,
        &valid.get("leaf_ffffffff").case,
        &leanvms.case,
    ] {
        let (path, text) = trace::file(case);
        all.add_file(&path, text.into_bytes());
    }

    let proofs = pop::file(&ChainId::FORGE, POP_PROOFS);
    let json = Json::parse(&proofs).unwrap();
    for (index, input) in crate::check::signatures(&json).unwrap().iter().enumerate() {
        all.add_signature(&format!("{POP_JSON}, signature {index}"), input.clone());
    }
    all.add_file(POP_JSON, proofs.into_bytes());
    all
}

/// The `format.md` of each suite of ours, which says what its families are.
pub const FORMATS: [(&str, &str); 9] = [
    (valid::SUITE, include_str!("valid.md")),
    (leaf_index::SUITE, include_str!("leaf_index.md")),
    (codeword::SUITE, include_str!("codeword.md")),
    (tampered::SUITE, include_str!("tampered.md")),
    (transplant::SUITE, include_str!("transplant.md")),
    (root::SUITE, include_str!("root.md")),
    (length::SUITE, include_str!("length.md")),
    (degenerate::SUITE, include_str!("degenerate.md")),
    (full_key::SUITE, include_str!("full_key.md")),
];
