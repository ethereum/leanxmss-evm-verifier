// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {VerifierConformance} from "./VerifierConformance.sol";

/// The gas of a signature that verifies, as a model: it depends on the leaf and on the digits of
/// the digest, and on nothing else. A contract gives the numbers of its verifier, in `leafGas`
/// and `chainGas`, and the test here checks them on every case that verifies.
/// `scripts/gas-model.py` finds the numbers again after a change of a verifier.
///
/// The digits of a codeword sum to 147, so every signature that verifies has the same 69 chain
/// steps: a chain at digit `d` takes `3 - d` of them. So what a chain adds is counted against
/// chains at digits 2 and 3 that take the same steps, which add nothing.
abstract contract GasModelConformance is VerifierConformance {
    /// What a signature that verifies costs at a leaf, with every chain at digit 2 or 3.
    function leafGas(uint32 leaf) internal pure virtual returns (uint256);

    /// What chain `chain` adds to that at a digit.
    function chainGas(uint256 chain, uint256 digit) internal pure virtual returns (int256);

    /// Whether the verifier under test accepts a case, called so that `vm.lastFrameGas()` is
    /// the frame to measure after it. It doesn't compare the gas with the bound of the contract,
    /// as `verifies` can: after a change of the verifier that takes more gas,
    /// `scripts/gas-model.py` reads the new numbers from here.
    function acceptsForGas(LeanXmssVectors.VerifyCase memory c) internal view virtual returns (bool);

    /// What a signature that verifies costs, from its leaf and the digits of its digest.
    function modelGas(uint32 leaf, uint256[72] memory digits) internal pure returns (uint256) {
        int256 gas = int256(leafGas(leaf));
        for (uint256 chain; chain < digits.length; chain++) {
            gas += chainGas(chain, digits[chain]);
        }
        return uint256(gas);
    }

    /// The model gives the gas of each of the 233 cases that verify, to the unit. They take
    /// every chain at every digit and paths of every shape, so the model has what a verification
    /// does. With `LEANXMSS_PRINT_GAS` the test prints what `scripts/gas-model.py` reads.
    function test_GasOfAValidCaseIsWhatTheModelGives() public {
        bool print = vm.envOr("LEANXMSS_PRINT_GAS", false);
        for (uint256 i; i < validPaths.length; i++) {
            (uint256 gas, uint32 leaf, uint256[72] memory digits) = this.gasOfCase(validPaths[i]);
            if (print) emit log_string(gasLine(gas, leaf, digits));
            else assertEq(gas, modelGas(leaf, digits), validPaths[i]);
        }
    }

    /// The gas that the verifier takes on a case that verifies, with its leaf and its digits.
    function gasOfCase(string calldata path)
        external
        view
        returns (uint256 gas, uint32 leaf, uint256[72] memory digits)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        assertTrue(acceptsForGas(c), path);
        gas = vm.lastFrameGas().gasTotalUsed;
        leaf = LeanXmssBuilder.leafOf(c.signature);
        digits = loops.digits(
            loops.messageDigest(
                LeanXmssBuilder.randomizerOf(c.signature),
                LeanXmssBuilder.parameterOf(c.publicKey),
                LeanXmssBuilder.rootOf(c.publicKey),
                leaf,
                c.message
            )
        );
    }

    /// `gas <gas> <leaf> <the 72 digits>`.
    function gasLine(uint256 gas, uint32 leaf, uint256[72] memory digits)
        internal
        pure
        returns (string memory line)
    {
        line = string.concat("gas ", vm.toString(gas), " ", vm.toString(uint256(leaf)), " ");
        for (uint256 chain; chain < digits.length; chain++) {
            line = string.concat(line, vm.toString(digits[chain]));
        }
    }

    /// The most that the chains add to the gas, over the digits with 69 chain steps: every
    /// digit of the first chain, which can have numbers of its own, with every number of the
    /// other 71 chains at each digit.
    function mostOfTheChains() internal pure returns (int256 most) {
        most = type(int256).min;
        for (uint256 first; first < 4; first++) {
            // The other chains have the steps that the first one leaves.
            uint256 steps = 69 - (3 - first);
            for (uint256 zeros; 3 * zeros <= steps; zeros++) {
                for (uint256 ones; 3 * zeros + 2 * ones <= steps; ones++) {
                    uint256 twos = steps - 3 * zeros - 2 * ones;
                    if (zeros + ones + twos > 71) continue;
                    int256 gas = chainGas(0, first);
                    gas += int256(zeros) * chainGas(1, 0) + int256(ones) * chainGas(1, 1);
                    gas += int256(twos) * chainGas(1, 2);
                    if (gas > most) most = gas;
                }
            }
        }
    }
}
