// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Vm} from "forge-std/Vm.sol";

/// Reads the leanXMSS vectors of `vectors/`, at the root of the repository: leanVM's cases, which
/// `xmss/sync-vectors.sh` writes, and the suites of this repository, which the generator in
/// `xmss/` writes, with `cases.json`, the list of every case.
///
/// The tests run on the cases of that list. What the list has to have is in the tests of the
/// generator, `xmss/src/suites/tests.rs`, which name each case of each family, and CI fails
/// unless the committed list is the one that the generator writes. `VectorsTest` has what
/// `forge test` can say alone: the list has its number of cases, and they are the directories.
library LeanXmssVectors {
    // forge-lint: disable-next-line(screaming-snake-case-const)
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// The vectors, from `contracts/`.
    string internal constant VECTORS = "../vectors/";
    /// The list of every case, each with its path from `VECTORS`.
    string internal constant CASES = "../vectors/cases.json";
    /// The proofs of possession.
    string internal constant POP = "../vectors/leanxmss_pop.json";

    /// How many of the cases verify.
    uint256 internal constant VALID = 233;

    /// The checks of a verification, as bits of `Case.fails`: the size of the three fields, that
    /// the digest is a codeword, and that the path reaches the root of the key.
    uint8 internal constant SIZE = 1;
    uint8 internal constant CODEWORD = 2;
    uint8 internal constant ROOT = 4;

    /// What the spec answers for a case: true, false, or null for a field of the wrong length.
    enum Output {
        True,
        False,
        Null
    }

    struct VerifyCase {
        bytes publicKey;
        bytes message;
        bytes signature;
        Output output;
    }

    /// An entry of `cases.json`. The generator writes it from what its own verification finds
    /// for the case.
    struct Case {
        /// The directory of the case, from `VECTORS`.
        string path;
        string suite;
        string family;
        /// The leaf index that the signature starts with. A signature of fewer than four bytes
        /// has none, and the list has null for it, which reads as zero here.
        uint32 leaf;
        /// The checks that the case fails. A case that fails none verifies.
        uint8 fails;
    }

    /// Every case of `cases.json`, in its order: suite by suite, and family by family. Forge
    /// parses the file for each of the five fields, so a test reads the list once.
    function cases() internal view returns (Case[] memory listed) {
        string memory list = vm.readFile(CASES);
        string[] memory paths = strings(list, ".cases[*].path");
        string[] memory suites = strings(list, ".cases[*].suite");
        string[] memory families = strings(list, ".cases[*].family");
        uint256[] memory leaves = abi.decode(vm.parseJson(list, ".cases[*].leaf"), (uint256[]));
        string[][] memory fails = abi.decode(vm.parseJson(list, ".cases[*].fails"), (string[][]));
        listed = new Case[](paths.length);
        for (uint256 i; i < paths.length; i++) {
            require(leaves[i] <= type(uint32).max, paths[i]);
            listed[i] = Case(paths[i], suites[i], families[i], uint32(leaves[i]), failsOf(fails[i]));
        }
    }

    /// The paths of the cases that verify, in the order of the list. It is one read of the
    /// file, for the set-up of a test.
    function validPaths() internal view returns (string[] memory paths) {
        paths = withOutput("true");
        require(paths.length == VALID, "unexpected number of cases that verify");
    }

    /// The paths of the cases whose output in the list is `true` or `false`, in its order. The
    /// cases in neither have null.
    function withOutput(string memory output) internal view returns (string[] memory) {
        return
            strings(vm.readFile(CASES), string.concat(".cases[?(@.output == ", output, ")].path"));
    }

    /// The paths of the cases whose leaf in the list isn't null, in its order.
    function withLeaf() internal view returns (string[] memory) {
        return strings(vm.readFile(CASES), ".cases[?(@.leaf >= 0)].path");
    }

    /// The cases of a suite, in the order of the list.
    function casesOf(string memory suite) internal view returns (Case[] memory found) {
        Case[] memory all = cases();
        uint256 count;
        for (uint256 i; i < all.length; i++) {
            if (eq(all[i].suite, suite)) count++;
        }
        found = new Case[](count);
        count = 0;
        for (uint256 i; i < all.length; i++) {
            if (eq(all[i].suite, suite)) found[count++] = all[i];
        }
    }

    /// The name of a case: the last directory of its path.
    function nameOf(Case memory c) internal pure returns (string memory) {
        string[] memory parts = vm.split(c.path, "/");
        return parts[parts.length - 1];
    }

    /// The output that follows from the checks that a case fails: true when it fails none, null
    /// when a field has the wrong length, and false otherwise. The spec checks the lengths first,
    /// so a case that fails the size fails nothing else.
    function outputOf(uint8 fails) internal pure returns (Output) {
        if (fails == 0) return Output.True;
        return fails == SIZE ? Output.Null : Output.False;
    }

    /// The checks that an entry of `cases.json` fails, as bits. The list has them in the order
    /// of a verification.
    function failsOf(string[] memory names) private pure returns (uint8 fails) {
        string[3] memory checks = ["size", "codeword", "root"];
        uint256 read;
        for (uint256 check; check < checks.length; check++) {
            if (read < names.length && eq(names[read], checks[check])) {
                fails |= uint8(1 << check);
                read++;
            }
        }
        require(read == names.length, "unexpected check");
    }

    /// The strings that a path with several matches gives in a JSON document.
    function strings(string memory json, string memory key) private pure returns (string[] memory) {
        return abi.decode(vm.parseJson(json, key), (string[]));
    }

    /// The case at `path`, from `VECTORS`: the `data.yaml` of that directory.
    function load(string memory path) internal view returns (VerifyCase memory c) {
        // The file is flat, so splitting it on the quotes gives the hex strings between fixed
        // separators.
        string[] memory parts =
            vm.split(vm.readFile(string.concat(VECTORS, path, "/data.yaml")), "'");
        require(parts.length == 7, "unexpected data.yaml");
        require(eq(parts[0], "input:\n  public_key: "), "unexpected data.yaml");
        require(eq(parts[2], "\n  message: "), "unexpected data.yaml");
        require(eq(parts[4], "\n  signature: "), "unexpected data.yaml");
        c.publicKey = vm.parseBytes(parts[1]);
        c.message = vm.parseBytes(parts[3]);
        c.signature = vm.parseBytes(parts[5]);
        string memory output = vm.trim(vm.replace(parts[6], "output: ", ""));
        if (eq(output, "true")) c.output = Output.True;
        else if (eq(output, "false")) c.output = Output.False;
        else if (eq(output, "null")) c.output = Output.Null;
        else revert("unexpected output");
    }

    function eq(string memory a, string memory b) internal pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }
}
