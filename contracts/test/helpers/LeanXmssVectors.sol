// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Vm} from "forge-std/Vm.sol";

/// The leanXMSS vectors: leanVM's, copied by `xmss/sync-vectors.sh`, and three kinds of cases in
/// the format of leanVM's. The fixed cases are built without a secret key at three leaves, and
/// `LeanXmssReferenceTest` writes them. The cases at the reserved leaves and past them are signed
/// with leanVM by the generator in `xmss/`. The cases of the index check are for the verifier of
/// sys-asm, and `LeanXmssWrapperTest` writes them.
library LeanXmssVectors {
    // forge-lint: disable-next-line(screaming-snake-case-const)
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// The vectors, which are at the root of the repository.
    string internal constant VECTORS = "../vectors/";
    /// The list of every case, each with its path from `VECTORS`.
    string internal constant CASES = "../vectors/cases.json";
    string internal constant DIR = "../vectors/leanvm/xmss/";
    /// The proofs of possession, which also have the number of reserved leaves.
    string internal constant POP = "../vectors/leanxmss_pop.json";
    /// The `verify` cases at the reserved leaves and past them, which leanVM signed.
    string internal constant RESERVED = "test/vectors/reserved/verify";
    /// How many of those cases are at reserved leaves drawn from a hash, under their second
    /// key: `drawn_<i>`. It is `DRAWN_LEAVES` in the generator of `xmss/`.
    uint256 internal constant DRAWN_LEAVES = 16;
    /// The `verify` cases that only the index check of the verifier of sys-asm rejects.
    string internal constant INDEX_CHECK = "test/vectors/index_check/verify";
    /// The bits of the fixed leaf that has some nodes of its path on each side.
    uint32 internal constant MIXED_BITS = 0x5aa5;

    struct VerifyCase {
        string name;
        bytes publicKey;
        bytes message;
        bytes signature;
        /// The case's output, with null (an input of the wrong length) as false.
        bool expected;
    }

    /// A leaf that has fixed cases. `name` is the directory of its cases in `test/vectors`, and
    /// the name of each case starts with `verify_<name>_`.
    struct FixedLeaf {
        string name;
        uint32 leaf;
    }

    struct SignatureIndexCase {
        string name;
        bytes signature;
        /// False when the output is null: a signature of the wrong length.
        bool accepted;
        uint256 index;
    }

    /// The number of reserved leaves of a key, which are its first ones: `XMSS_RESERVED_LEAVES`
    /// in the consensus specs. The verifier of sys-asm only accepts a signature at one of them.
    /// The generator in `xmss/` has the number, and writes it with the proofs of possession.
    ///
    /// The number is a power of two, since the verifier of sys-asm checks the index with a mask,
    /// and at most 2^16, since that verifier only follows the spec in the first bottom tree.
    function reservedLeaves() internal view returns (uint32 reserved) {
        reserved = uint32(vm.parseJsonUint(vm.readFile(POP), ".reservedLeaves"));
        require(reserved >= 4 && reserved <= 1 << 16, "unexpected number of reserved leaves");
        require(reserved & (reserved - 1) == 0, "unexpected number of reserved leaves");
    }

    /// The leaves of the fixed cases, for that number of reserved leaves. They are leaf zero,
    /// where every node of both paths is a left child, the last reserved leaf, where every node
    /// of the bottom path below the bit that a reserved leaf doesn't have is a right child, and
    /// a reserved leaf with nodes on both sides.
    function fixedLeaves(uint32 reserved) internal pure returns (FixedLeaf[3] memory) {
        return [
            FixedLeaf("leaf0", 0),
            FixedLeaf("leaf_last", reserved - 1),
            FixedLeaf("leaf_mixed", MIXED_BITS & (reserved - 1))
        ];
    }

    /// The directory of the fixed cases at a leaf.
    function fixedDir(FixedLeaf memory f) internal pure returns (string memory) {
        return string.concat("test/vectors/", f.name, "/verify");
    }

    /// The directory of a fixed case at a leaf, from what follows `verify_<leaf>_` in its name.
    function fixedCaseDir(FixedLeaf memory f, string memory kind)
        internal
        pure
        returns (string memory)
    {
        return string.concat(fixedDir(f), "/verify_", f.name, "_", kind);
    }

    /// leanVM's `verify` cases.
    function loadVerify() internal view returns (VerifyCase[] memory) {
        return loadVerify(string.concat(DIR, "verify"));
    }

    /// The `verify` cases of `dir`, one directory per case.
    function loadVerify(string memory dir) internal view returns (VerifyCase[] memory cases) {
        string[] memory dirs = caseDirs(dir);
        cases = new VerifyCase[](dirs.length);
        for (uint256 i; i < dirs.length; i++) {
            cases[i] = loadCase(dirs[i]);
        }
    }

    /// The `verify` case of the directory `dir`.
    function loadCase(string memory dir) internal view returns (VerifyCase memory c) {
        c.name = name(dir);
        // The files are flat, so splitting on the quotes yields the hex strings between fixed
        // separators.
        string[] memory parts = split(dir);
        require(parts.length == 7, "unexpected data.yaml");
        require(eq(parts[0], "input:\n  public_key: "), "unexpected data.yaml");
        require(eq(parts[2], "\n  message: "), "unexpected data.yaml");
        require(eq(parts[4], "\n  signature: "), "unexpected data.yaml");
        c.publicKey = vm.parseBytes(parts[1]);
        c.message = vm.parseBytes(parts[3]);
        c.signature = vm.parseBytes(parts[5]);
        string memory output = vm.trim(vm.replace(parts[6], "output: ", ""));
        if (eq(output, "true")) c.expected = true;
        else require(eq(output, "false") || eq(output, "null"), "unexpected output");
    }

    function loadSignatureIndex() internal view returns (SignatureIndexCase[] memory cases) {
        string[] memory dirs = caseDirs(string.concat(DIR, "signature_index"));
        cases = new SignatureIndexCase[](dirs.length);
        for (uint256 i; i < dirs.length; i++) {
            SignatureIndexCase memory c = cases[i];
            c.name = name(dirs[i]);
            string[] memory parts = split(dirs[i]);
            require(parts.length == 3, "unexpected data.yaml");
            require(eq(parts[0], "input:\n  signature: "), "unexpected data.yaml");
            c.signature = vm.parseBytes(parts[1]);
            string memory output = vm.trim(vm.replace(parts[2], "output: ", ""));
            if (!eq(output, "null")) {
                c.accepted = true;
                c.index = vm.parseUint(output);
            }
        }
    }

    /// Whether a case can be passed as `verify(bytes32, bytes32, bytes)`.
    function representable(VerifyCase memory c) internal pure returns (bool) {
        return c.publicKey.length == 32 && c.message.length == 32;
    }

    function eq(string memory a, string memory b) internal pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }

    function startsWith(string memory s, string memory prefix) internal pure returns (bool) {
        if (bytes(s).length < bytes(prefix).length) return false;
        for (uint256 i; i < bytes(prefix).length; i++) {
            if (bytes(s)[i] != bytes(prefix)[i]) return false;
        }
        return true;
    }

    /// The directories of the cases in `dir`.
    function caseDirs(string memory dir) private view returns (string[] memory dirs) {
        Vm.DirEntry[] memory entries = vm.readDir(dir);
        dirs = new string[](entries.length);
        uint256 n;
        for (uint256 i; i < entries.length; i++) {
            if (entries[i].isDir) dirs[n++] = entries[i].path;
        }
        assembly {
            mstore(dirs, n)
        }
    }

    function name(string memory dir) private pure returns (string memory) {
        string[] memory path = vm.split(dir, "/");
        return path[path.length - 1];
    }

    /// A case's file, split on its quotes.
    function split(string memory dir) private view returns (string[] memory) {
        return vm.split(vm.readFile(string.concat(dir, "/data.yaml")), "'");
    }
}
