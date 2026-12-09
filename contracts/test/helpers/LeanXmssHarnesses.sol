// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmss} from "../../src/LeanXmss.sol";
import {LeanXmssReference} from "./LeanXmssReference.sol";

/// The unrolled verifier, `src/LeanXmss.sol`, behind external functions, so that a test gives it
/// a public key, message and signature in calldata, in a frame of its own.
contract LeanXmssHarness {
    function verify(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        external
        pure
        returns (bool)
    {
        return LeanXmss.verify(publicKey, message, signature);
    }

    function signatureIndex(bytes calldata signature) external pure returns (uint32) {
        return LeanXmss.signatureIndex(signature);
    }

    /// The whole word that `signatureIndex` leaves. A `uint32` that goes through the ABI loses
    /// what it has above its 32 bits, and a caller in assembly reads the word.
    function signatureIndexWord(bytes calldata signature) external pure returns (uint256 word) {
        uint32 index = LeanXmss.signatureIndex(signature);
        assembly ("memory-safe") {
            word := index
        }
    }
}

/// The verifier with loops, and its parts. `root` tells which check rejects a signature that
/// doesn't verify, and the other parts are what a trace of a verification has.
contract LeanXmssReferenceHarness {
    function verify(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        external
        pure
        returns (bool)
    {
        return LeanXmssReference.verify(publicKey, message, signature);
    }

    function root(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        external
        pure
        returns (bool, bytes18)
    {
        return LeanXmssReference.root(publicKey, message, signature);
    }

    function leafIndex(bytes calldata signature) external pure returns (uint32) {
        return LeanXmssReference.leafIndex(signature);
    }

    function messageDigest(
        bytes18 randomizer,
        bytes18 parameter,
        bytes18 pkRoot,
        uint32 e,
        bytes calldata message
    ) external pure returns (bytes18) {
        return LeanXmssReference.messageDigest(randomizer, parameter, pkRoot, e, message);
    }

    function digits(bytes18 digest) external pure returns (uint256[72] memory) {
        return LeanXmssReference.digits(digest);
    }

    function chainEnds(bytes18 parameter, uint32 e, uint256[72] memory x, bytes calldata values)
        external
        pure
        returns (bytes memory)
    {
        return LeanXmssReference.chainEnds(parameter, e, x, values);
    }

    function otsLeaf(
        bytes18 parameter,
        bytes18 pkRoot,
        uint32 e,
        bytes calldata message,
        bytes18 randomizer,
        bytes calldata values
    ) external pure returns (bool, bytes18) {
        return LeanXmssReference.otsLeaf(parameter, pkRoot, e, message, randomizer, values);
    }

    function parent(bytes18 parameter, uint32 e, uint256 level, bytes18 node, bytes18 sibling)
        external
        pure
        returns (bytes18)
    {
        return LeanXmssReference.parent(parameter, e, level, node, sibling);
    }
}

/// Calls the unrolled verifier from a frame that has used memory, which `verify` works over.
contract LeanXmssMemoryHarness {
    /// Verifies in the memory of a new frame. Returns the gas that `verify` took too, without
    /// the ABI decoding that the harness does before it.
    function verify(bytes calldata publicKey, bytes calldata message, bytes calldata signature)
        external
        view
        returns (bool ok, uint256 gasUsed)
    {
        gasUsed = gasleft();
        ok = LeanXmss.verify(publicKey, message, signature);
        gasUsed -= gasleft();
    }

    /// Verifies after allocating `size` bytes, and reverts unless `verify` left them, the free
    /// memory pointer and the zero slot as they were. Returns the gas that `verify` took too.
    function verifyAfterAllocating(
        bytes calldata publicKey,
        bytes calldata message,
        bytes calldata signature,
        uint256 size
    ) external view returns (bool ok, uint256 gasUsed) {
        bytes memory allocated = new bytes(size);
        for (uint256 i; i < size; i++) {
            allocated[i] = bytes1(uint8(i * 31 + 7));
        }
        bytes32 contents = keccak256(allocated);
        bytes32 free;
        assembly ("memory-safe") {
            free := mload(0x40)
        }
        gasUsed = gasleft();
        ok = LeanXmss.verify(publicKey, message, signature);
        gasUsed -= gasleft();
        bytes32 freeAfter;
        bytes32 zero;
        assembly ("memory-safe") {
            freeAfter := mload(0x40)
            zero := mload(0x60)
        }
        require(freeAfter == free && zero == 0);
        require(allocated.length == size && keccak256(allocated) == contents);
    }

    /// Verifies with `0xff` in the `size` bytes from the free memory pointer on, which `verify`
    /// works over when its caller has allocated less than it needs.
    function verifyOverOnes(
        bytes calldata publicKey,
        bytes calldata message,
        bytes calldata signature,
        uint256 size
    ) external pure returns (bool) {
        assembly ("memory-safe") {
            let free := mload(0x40)
            for { let offset := 0 } lt(offset, size) { offset := add(offset, 0x20) } {
                mstore(add(free, offset), not(0))
            }
        }
        return LeanXmss.verify(publicKey, message, signature);
    }

    /// Two verifications in one frame, one after the other.
    function verifyTwo(
        bytes[2] calldata publicKey,
        bytes[2] calldata message,
        bytes[2] calldata signature
    ) external pure returns (bool first, bool second) {
        first = LeanXmss.verify(publicKey[0], message[0], signature[0]);
        second = LeanXmss.verify(publicKey[1], message[1], signature[1]);
    }
}
