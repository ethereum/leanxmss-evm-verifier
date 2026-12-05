// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {Test} from "forge-std/Test.sol";
import {Vm} from "forge-std/Vm.sol";
import {LeanXmssHarness} from "./LeanXmss.t.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// Calls a contract and returns the gas that call's frame used.
contract Meter {
    // forge-lint: disable-next-line(screaming-snake-case-const)
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function measure(address to, bytes calldata data) external returns (uint256) {
        (bool ok,) = to.call(data);
        require(ok);
        return vm.lastCallGas().gasTotalUsed;
    }
}

contract VerifyGasTest is Test {
    /// Snapshots two numbers in `snapshots/verify.json` for each of three signatures that verify:
    /// the gasUsed of a transaction calling `verify`, which includes its intrinsic gas or calldata
    /// floor, and the gas of that call's execution alone, ABI decoding included. Forge only runs
    /// a call from a test as its own transaction under isolation, which is on by default since
    /// Foundry 1.9.0, and only for a CALL. `verify` is pure, so the test calls it with a low-level
    /// call.
    ///
    /// The signatures are the cases of the `valid` suite at leaf 0, where a proof of possession
    /// is, and at the last leaf, and leanVM's test signature. Every node of the path is a left
    /// child at leaf 0 and a right child at the last leaf, and leanVM's leaf has both.
    function test_VerifyGas() public {
        vm.skip(!vm.isIsolateMode(), "measures transactions, so needs --isolate");
        string memory group = "verify";
        address harness = address(new LeanXmssHarness());
        Meter meter = new Meter();
        string[3] memory paths = [
            "verify/valid/leaf_00000000",
            "verify/valid/leaf_ffffffff",
            "leanvm/xmss/verify/verify_valid"
        ];
        uint32[3] memory leaves = [0, 0xffffffff, 0xa5c37e19];
        for (uint256 i; i < paths.length; i++) {
            LeanXmssVectors.VerifyCase memory c =
                LeanXmssVectors.loadCase(string.concat(LeanXmssVectors.VECTORS, paths[i]));
            assertEq(LeanXmssHarness(harness).signatureIndex(c.signature), leaves[i], paths[i]);
            bytes memory data = abi.encodeCall(
                LeanXmssHarness.verify, (bytes32(c.publicKey), bytes32(c.message), c.signature)
            );
            (bool ok, bytes memory ret) = harness.call(data);
            assertTrue(ok && abi.decode(ret, (bool)), paths[i]);
            vm.snapshotGasLastCall(group, string.concat("transaction ", paths[i]));
            vm.snapshotValue(
                group, string.concat("execution ", paths[i]), meter.measure(harness, data)
            );
        }
    }
}
