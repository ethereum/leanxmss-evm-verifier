// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test, console} from "forge-std/Test.sol";
import {LeanXmssSuites} from "./LeanXmssSuites.sol";
import {LeanXmssVectors} from "./LeanXmssVectors.sol";

/// What a mutant of the verifier with loops has: `verify`, as `LeanXmssReferenceHarness` has it.
interface LeanXmssMutant {
    function verify(bytes32 publicKey, bytes32 message, bytes calldata signature)
        external
        pure
        returns (bool);
}

/// Runs a mutant of the verifier with loops on the committed cases, and logs the ones that it
/// answers otherwise than the case says. A mutant is `LeanXmssReference` with one mistake, and
/// the cases have to show it.
///
/// `scripts/reference-mutants.py` writes the mutants of `LeanXmssReference.mutants.toml`, with
/// a test contract that calls `replay` on each, and reads the logs. So nothing of `forge test`
/// runs this contract.
abstract contract LeanXmssMutantReplay is Test {
    /// The gas that a mutant gets for a case. The verifier takes 1.3M at most, so a mutant that
    /// uses this much doesn't end.
    uint256 internal constant GAS_OF_A_CASE = 30_000_000;

    /// Runs `mutant` on the cases of `families`, each as `suite/family`, or on every case when
    /// the list is empty. For each case that it gets wrong it logs `accepts` or `rejects`, which
    /// is what it does, and the suite, the family and the name of the case.
    ///
    /// Its last line is `replayed`, the number of cases that the mutant ran on, the number that
    /// it couldn't be given and the number of cases there are. So a test with no logs can't
    /// pass for a mutant with no mistake.
    function replay(address mutant, string[] memory families) internal view {
        LeanXmssSuites.Case[] memory cases = LeanXmssSuites.all();
        uint256 ran;
        uint256 otherSizes;
        for (uint256 i; i < cases.length; i++) {
            if (!among(families, string.concat(cases[i].suite, "/", cases[i].family))) continue;
            if (this.replayCase(mutant, cases[i])) ran++;
            else otherSizes++;
        }
        console.log("replayed", ran, otherSizes, cases.length);
    }

    /// Whether `family` is one of `families`, or the list is empty.
    function among(string[] memory families, string memory family) private pure returns (bool) {
        for (uint256 i; i < families.length; i++) {
            if (LeanXmssVectors.eq(families[i], family)) return true;
        }
        return families.length == 0;
    }

    /// Runs `mutant` on a case, and returns whether its key and its message are 32 bytes:
    /// `verify` takes that much for each, so no mutant can be given another size. It is a call
    /// of its own, so that a test doesn't keep the memory of every case.
    function replayCase(address mutant, LeanXmssSuites.Case calldata listed)
        external
        view
        returns (bool)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(LeanXmssSuites.path(listed));
        if (c.publicKey.length != 32 || c.message.length != 32) return false;

        bool accepted = accepts(mutant, bytes32(c.publicKey), bytes32(c.message), c.signature);
        if (accepted != (listed.fails == 0)) {
            console.log(
                accepted ? "accepts" : "rejects",
                string.concat(listed.suite, "/", listed.family, "/", listed.name)
            );
        }
        return true;
    }

    /// Whether `mutant` accepts a signature. A revert is a rejection, as it is for the wrapper
    /// of sys-asm. A mutant that runs out of gas has no answer, and the test fails.
    function accepts(address mutant, bytes32 key, bytes32 message, bytes memory signature)
        internal
        view
        returns (bool)
    {
        bytes memory input = abi.encodeCall(LeanXmssMutant.verify, (key, message, signature));
        // A call gets 63/64 of the gas that is left, at most.
        require(gasleft() > 2 * GAS_OF_A_CASE, "the test has no gas left for a case");
        uint256 gasBefore = gasleft();
        (bool ok, bytes memory answer) = mutant.staticcall{gas: GAS_OF_A_CASE}(input);
        require(ok || gasBefore - gasleft() < GAS_OF_A_CASE, "the mutant ran out of gas");
        return ok && answer.length == 32 && abi.decode(answer, (uint256)) == 1;
    }
}
