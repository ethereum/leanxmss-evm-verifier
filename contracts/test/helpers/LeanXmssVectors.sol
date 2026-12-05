// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Vm} from "forge-std/Vm.sol";

/// Reads the leanXMSS vectors of `vectors/`, at the root of the repository: leanVM's cases, which
/// `xmss/sync-vectors.sh` writes, and the suites of this repository, which the generator in
/// `xmss/` writes. `LeanXmssSuites` has the cases that must be there.
library LeanXmssVectors {
    // forge-lint: disable-next-line(screaming-snake-case-const)
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// The vectors, from `contracts/`.
    string internal constant VECTORS = "../vectors/";
    /// The list of every case, each with its path from `VECTORS`.
    string internal constant CASES = "../vectors/cases.json";
    /// The proofs of possession.
    string internal constant POP = "../vectors/leanxmss_pop.json";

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
