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

It needs `kurtosis`, `docker`, `cast`, `jq` and `cargo`, and takes about 2 minutes once Docker
has the images. The workflow `devnet registrations` runs it on every pull request, and the
summary of its job has what was registered.

The released image of the genesis generator still has the contracts of the two-layer leanXMSS,
which take signatures of 2404 bytes and reject every proof that is signed here. So the script
fails with that image, at its first valid proof. While [`PENDING`](PENDING) exists, the
workflow does nothing on a pull request. A run that someone starts still runs, and
[Versions](#versions) says how to start one with the contracts of a pull request of the genesis
generator.

## What it checks

The script starts a devnet with [Kurtosis](https://github.com/kurtosis-tech/kurtosis) and
[ethereum-package](https://github.com/ethpandaops/ethereum-package), with one node of each of
geth, Nethermind, Besu, Reth and Erigon, all of them with Lighthouse. Then the generator in
[`xmss/`](../xmss/) signs three proofs of possession for the chain ID of the devnet, and the
signatures that a registration must reject.

Each contract gets ten requests, each one in a transaction:

- The three valid proofs. Each one has to log its record, `sender ‖ bls_pubkey ‖ pq_data`, and
  be in the queue, in the storage slots that the system call will read.
- Four requests that are right in everything but their leaf, which is 1, 2^8, 2^16 and 2^31: a
  bit in each byte of the index. Their signatures verify, so the contract's check of the leaf
  is what rejects them.
- A proof without the domain.
- A proof for another chain, the one with the chain ID after the devnet's.
- A valid proof that pays one wei less than the fee.

The last seven have to revert. Their transactions are sent with a fixed gas limit, so they are
in blocks too, and every client executes them.

At the end every client must have the blocks of the 20 transactions, with the same hash. A
client whose EVM gave another result for a request would have rejected its block.

## What it doesn't check

The devnet never reaches the fork, so nothing reads the queue. The run says nothing about the
system call, or about what the consensus layer does with a record.

The BLS keys of the requests aren't keys of validators of the devnet, and the senders aren't
their withdrawal addresses. The contracts check neither, and the consensus layer will.

## Versions

The script names the commit of ethereum-package that it runs and the image of the genesis
generator, in `ETHEREUM_PACKAGE` and `GENESIS_GENERATOR`. The contracts are at the addresses
that the image has, which the script reads from it. They are provisional, and change with the
bytecode.

The environment can set both, and `EL_CLIENTS`. To try the contracts of a pull request of the
genesis generator, build its image and name it:

```sh
docker build -t genesis-generator:devnet <path to ethereum-genesis-generator>
GENESIS_GENERATOR=genesis-generator:devnet ./registrations.sh
```

The workflow does the same when it is started with a ref of that repository:

```sh
gh workflow run devnet-registrations.yml -f generator_ref=refs/pull/<number>/head
```
