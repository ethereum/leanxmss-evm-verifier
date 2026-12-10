# Devnet

`registrations.sh` registers post-quantum keys on a live devnet, in the two contracts of
[EIP-8483](https://github.com/ethereum/EIPs/pull/12609), with proofs of possession that leanVM
signs.

The tests of [`contracts/`](../contracts/) and the ones of sys-asm run the contracts in the EVM
of Foundry. On the devnet a registration is a transaction: the contracts are the ones that
[ethereum-genesis-generator](https://github.com/ethpandaops/ethereum-genesis-generator) puts in
genesis, the proofs sign the chain ID of the devnet, and every execution client executes the
requests.

The devnet needs no client that implements EIP-8483. The contracts queue requests before the
fork that reads them: until the first system call the excess slot holds `PRE_FORK`, and a
request pays a fixed fee and waits in the queue.

```sh
./registrations.sh                    # starts a devnet, registers and removes the devnet
./registrations.sh --keep             # leaves the devnet running
./registrations.sh --enclave <name>   # uses the enclave with that name, if it runs
```

It needs `kurtosis`, `docker`, `git`, `cast`, `jq` and `cargo`, and takes 2 to 3 minutes once
Docker has the images. The workflow `devnet registrations` runs it on every pull request, and
the summary of its job has what was registered.

No release of the genesis generator has the contracts of sys-asm that are tested here yet. The
last one, 6.2.11, has the contracts of the two-layer leanXMSS, which take signatures of 2404
bytes and reject every proof that is signed here. So the script builds the image of the
generator itself, from the commit of
[ethereum-genesis-generator#351](https://github.com/ethpandaops/ethereum-genesis-generator/pull/351)
that it names. The first run takes a few minutes more for that, and Docker keeps the image for
the next ones.

## What it checks

The script starts a devnet with [Kurtosis](https://github.com/kurtosis-tech/kurtosis) and
[ethereum-package](https://github.com/ethpandaops/ethereum-package), with one node of each of
geth, Nethermind, Besu, Reth and Erigon, all of them with Lighthouse. It first compares the
code at the address of each contract with the runtime of sys-asm in
[`contracts/test/sys-asm`](../contracts/test/sys-asm), and stops if they differ. Then the
generator in [`xmss/`](../xmss/) writes the file of proofs of possession for the chain ID of
the devnet, as it writes [`vectors/leanxmss_pop.json`](../vectors/leanxmss_pop.json) for the
tests.

Each contract gets every request of that file, each one in a transaction, and one more:

- The four that register: three proofs, and one whose last sibling is zeros. Each one has to
  log its record, `sender ‖ bls_pubkey ‖ pq_data` (104 bytes for builders, 140 bytes for
  validators), and be in the queue, in the storage slots that the system call will read (4 slots
  for builders, 5 for validators).
- The 60 that a contract has to reject, each one built for a mistake that a contract can make.
  32 are right in everything but their leaf, which is `2^k` for each bit of the index, and
  3 more are at leaves with several bits. Their signatures verify, so the contract's check of
  the leaf is what rejects them. 18 sign what a wrong computation of the message gives, like
  the message without the domain, with a 32-byte XMSS key or with dirty padding bytes. 2 have a
  digest that isn't a codeword, 3 reach another root than the key's, and 2 are proofs for other
  chains. The [README of the vectors](../vectors/README.md#proofs-of-possession) has each one.
- A proof that registers, with one wei less than the fee.

A validator's request has 36 bytes that the proof doesn't sign, and each one is sent with the
`pqData` of its entry.

The 61 that don't register have to revert. Their transactions are sent with a fixed gas limit,
so they are in blocks too, and every client executes them. An account sends 16 requests at a
time and waits for their blocks, since geth and reth give a sender 16 slots in their pool by
default.

At the end every client must have the blocks of the 130 transactions, with the same hash. A
client whose EVM gave another result for a request would have rejected its block.

## What it doesn't check

The devnet never reaches the fork, so nothing reads the queue. The run says nothing about the
system call, or about what the consensus layer does with a record.

The BLS keys of the requests aren't keys of validators of the devnet, and the senders aren't
their withdrawal addresses. The contracts check neither, and the consensus layer will.

## Versions

The script names the commit of ethereum-package that it runs, in `ETHEREUM_PACKAGE`, and the
commit of the genesis generator that it builds the image from, in `GENESIS_GENERATOR_COMMIT`.
ethereum-package has no release with the switch for the contracts yet, and the generator has
none with the contracts that are tested here. Once the generator has one, the script can name
its image and build nothing.

The contracts are at the addresses that the image has, which the script reads from it. They
are provisional, and change with the bytecode.

The environment can set `ETHEREUM_PACKAGE` and `EL_CLIENTS`. It can also set
`GENESIS_GENERATOR`, to an image that the devnet uses in the place of the one that the script
builds. To try the contracts of another commit of the genesis generator, build its image and
name it:

```sh
docker build -t genesis-generator:devnet <path to ethereum-genesis-generator>
GENESIS_GENERATOR=genesis-generator:devnet ./registrations.sh
```

The workflow does the same when it is started with a ref of that repository:

```sh
gh workflow run devnet-registrations.yml -f generator_ref=refs/pull/<number>/head
```
