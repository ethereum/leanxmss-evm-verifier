#!/usr/bin/env bash
# Registers post-quantum keys on a live devnet, with proofs of possession that leanVM signs.
#
#     devnet/registrations.sh [--enclave <name>] [--keep]
#
# The two registration contracts of EIP-8483 queue requests before the fork that reads them:
# until the first system call a request pays a fixed fee and waits in the queue. So a devnet
# whose clients know nothing of EIP-8483 takes registrations, as long as its genesis has the
# contracts. This script starts one and registers on it:
#
#  1. It starts a devnet with Kurtosis and ethereum-package, with a node of each execution
#     client in EL_CLIENTS. The genesis generator puts the two contracts in genesis. No
#     release of it has the contracts that are tested here yet, so the script builds its
#     image from the commit in GENESIS_GENERATOR_COMMIT, once.
#  2. It stops unless the code at the two addresses is the runtime of the two contracts of
#     sys-asm, as contracts/test/sys-asm has it.
#  3. It writes the file of proofs of possession for the chain ID of the devnet, with the
#     generator in xmss/. The file has the requests that a contract has to accept, and many
#     that it has to reject, each one built for a mistake that a contract can make.
#  4. It sends each contract every request of the file, and a valid one that pays less than the
#     fee. Every request is a transaction, so the rejected ones are in blocks too.
#  5. It fails unless each request that registers logged its record and is in the queue, in the
#     storage that the system call will read, and each of the others reverted.
#  6. It fails unless every execution client has the blocks of those transactions.
#
# No client reads the queue yet, so the run says nothing about what the fork does with it.
#
# It needs kurtosis, docker, git, cast, jq and cargo.
#
# --enclave names the Kurtosis enclave. If one with that name runs, the script uses it and
# leaves it running. Otherwise it starts one and removes it at the end, unless --keep is given.
#
# The environment can set:
#   ETHEREUM_PACKAGE   the package that Kurtosis runs, at a tag, a branch or a full commit
#   GENESIS_GENERATOR  an image of ethereum-genesis-generator to build the genesis with, in
#                      the place of the one that the script builds. The contracts are at the
#                      addresses that the image has.
#   EL_CLIENTS         the execution clients, one node each
set -euo pipefail
# A command that fails inside $(...) stops the script too. Without it, a field that a file of
# proofs doesn't have would be sent as no bytes, and the contract would reject the request for
# its size.
shopt -s inherit_errexit

# ethereum-package has no release with the switch for the contracts yet, so this is a commit.
ETHEREUM_PACKAGE=${ETHEREUM_PACKAGE:-github.com/ethpandaops/ethereum-package@8cd8b0fbb7a55cfef098b12b48439bb9eb2b333d}
# Nor has ethereum-genesis-generator one with the contracts of sys-asm that are tested here:
# 6.2.11 has the ones of the two-layer leanXMSS. So this is a commit too, the one of
# ethpandaops/ethereum-genesis-generator#351. There is no image of it to pull, so the script
# builds it, unless GENESIS_GENERATOR names an image.
GENESIS_GENERATOR_REPO=https://github.com/ethpandaops/ethereum-genesis-generator
GENESIS_GENERATOR_COMMIT=539592e605580540227a86e4ef62848be2b8a0cd
GENESIS_GENERATOR=${GENESIS_GENERATOR:-}
EL_CLIENTS=${EL_CLIENTS:-geth nethermind besu reth erigon}
CL_CLIENT=lighthouse

# ethereum-package only asks for the contracts when the fork has an epoch. The devnet never
# reaches this one, and its clients don't know the fork.
FORK_EPOCH=100000

# The first two accounts that ethereum-package funds in genesis, whose keys are public. Each
# one sends the requests of one contract.
declare -A key=(
  [validator]=0xbcdf20249abf0ed6d944c0288fad489e33f66b3960d9e6229c1cd214ed3bbe31
  [builder]=0x39725efee3fb28614de3bacaffe4cc4bd8c436257e2c8bb887c4b5c4be45e76d
)

# The gas limit of every transaction. A registration takes up to 250k. It is fixed because a
# node doesn't estimate the gas of a request that reverts.
GAS_LIMIT=1000000

# The storage of a contract. The excess slot holds PRE_FORK until the first system call. An
# item of the queue takes a slot for the sender and one for each 32 bytes of the input.
PRE_FORK=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe
SLOT_EXCESS=0
SLOT_COUNT=1
QUEUE_HEAD=2
QUEUE_TAIL=3
QUEUE_OFFSET=4
declare -A item_slots=([validator]=5 [builder]=4)

VALID_PROOFS=3
# The requests of an account that wait for a block at once. geth and reth give a sender 16
# slots in their pool by default, so the requests are sent in parts.
PART=16
# The seconds to wait for the chain to start, and for a transaction to be in a block.
TIMEOUT=600

die() {
  echo "error: $*" >&2
  exit 1
}

usage() {
  echo "usage: $0 [--enclave <name>] [--keep]" >&2
  exit 2
}

enclave=leanxmss-registrations
keep=false
while [[ $# -gt 0 ]]; do
  case $1 in
    --enclave)
      [[ $# -ge 2 ]] || usage
      enclave=$2
      shift 2
      ;;
    --keep)
      keep=true
      shift
      ;;
    *) usage ;;
  esac
done

for tool in kurtosis docker git cast jq cargo; do
  command -v "$tool" >/dev/null || die "no $tool"
done

root=$(cd "$(dirname "$0")/.." && pwd)
read -ra clients <<<"$EL_CLIENTS"
work=$(mktemp -d)
started=false
cleanup() {
  rm -rf "$work"
  if $started && ! $keep; then
    kurtosis enclave rm -f "$enclave" >/dev/null
  fi
}
trap cleanup EXIT

# --- The devnet ---------------------------------------------------------------------------

# The image of the genesis generator at GENESIS_GENERATOR_COMMIT. Docker keeps it under the
# name of the commit, so only the first run builds it.
if [[ -z $GENESIS_GENERATOR ]]; then
  GENESIS_GENERATOR=genesis-generator:$GENESIS_GENERATOR_COMMIT
  if ! docker image inspect "$GENESIS_GENERATOR" >/dev/null 2>&1; then
    echo "building $GENESIS_GENERATOR"
    git init -q "$work/generator"
    git -C "$work/generator" fetch -q --depth 1 "$GENESIS_GENERATOR_REPO" "$GENESIS_GENERATOR_COMMIT"
    git -C "$work/generator" checkout -q FETCH_HEAD
    docker build -t "$GENESIS_GENERATOR" "$work/generator"
  fi
fi

# The address of the contract of a role, from the file that the generator reads it from.
address() {
  docker run --rm --entrypoint sed "$GENESIS_GENERATOR" -n \
    "s/^eip8483_$1_registration_address: \"\(0x[0-9a-fA-F]\{40\}\)\"\$/\1/p" \
    /apps/el-gen/system-contracts.yaml
}
declare -A contract
for role in validator builder; do
  contract[$role]=$(address "$role")
  [[ -n ${contract[$role]} ]] ||
    die "no address of the $role contract of EIP-8483 in $GENESIS_GENERATOR"
done

if kurtosis enclave inspect "$enclave" >/dev/null 2>&1; then
  echo "using the enclave $enclave, which runs already"
else
  {
    echo "participants:"
    for client in "${clients[@]}"; do
      echo "  - el_type: $client"
      echo "    cl_type: $CL_CLIENT"
    done
    echo "network_params:"
    echo "  eip8483_fork_epoch: $FORK_EPOCH"
    echo "additional_services: []"
    echo "ethereum_genesis_generator_params:"
    echo "  image: $GENESIS_GENERATOR"
  } >"$work/network_params.yaml"
  started=true
  kurtosis run --enclave "$enclave" "$ETHEREUM_PACKAGE" --args-file "$work/network_params.yaml"
fi

# The RPC of each execution client. ethereum-package numbers the nodes from 1, with as many
# digits as their number has. The port is named rpc, and ws-rpc in Erigon.
count=${#clients[@]}
rpcs=()
for i in "${!clients[@]}"; do
  service=$(printf 'el-%0*d-%s-%s' "${#count}" "$((i + 1))" "${clients[i]}" "$CL_CLIENT")
  url=$(kurtosis port print "$enclave" "$service" rpc 2>/dev/null) ||
    url=$(kurtosis port print "$enclave" "$service" ws-rpc)
  [[ $url == http* ]] || url=http://$url
  rpcs+=("$url")
done
# Requests go to the first client, and the others get them from it.
rpc=${rpcs[0]}

# Every client has to be past genesis before a request is sent.
deadline=$((SECONDS + TIMEOUT))
for i in "${!clients[@]}"; do
  until [[ $(cast block-number --rpc-url "${rpcs[i]}" 2>/dev/null || echo 0) -gt 0 ]]; do
    ((SECONDS < deadline)) || die "${clients[i]} has no block after $TIMEOUT s"
    sleep 2
  done
done

chain_id=$(cast chain-id --rpc-url "$rpc")

# The contracts of the devnet have to be the ones of sys-asm that this repository tests. A
# genesis generator with other contracts, like the ones of an older scheme, shows here and not
# as a proof that fails.
sys_asm=$root/contracts/test/sys-asm
for role in validator builder; do
  expected=0x$(<"$sys_asm/pq_${role}_registrations/main.hex")
  [[ $(cast code --rpc-url "$rpc" "${contract[$role]}") == "$expected" ]] ||
    die "the code at ${contract[$role]} isn't the $role contract of sys-asm at $(<"$sys_asm/COMMIT"): $GENESIS_GENERATOR has other contracts"
done

# --- The requests -------------------------------------------------------------------------

# The proofs for the devnet.
vectors=$work/leanxmss_pop.json
(cd "$root/xmss" &&
  cargo run --release --locked -- pop \
    --chain-id "$chain_id" --proofs "$VALID_PROOFS" --out "$vectors")
# A file has its chain ID in hex.
[[ $(($(jq -er .chainId "$vectors"))) -eq $chain_id ]] ||
  die "the proofs aren't for the chain of the devnet, $chain_id"

# The entries of the file, each as its path, a name and whether it registers. A file for
# another chain than 31337 leaves some entries out, and says which in `leftOut`.
mapfile -t entries < <(jq -er '
  def list($key): .[$key] // [] | to_entries[]
    | [".\($key)[\(.key)]", "\($key) \(.value.name // .key)", .value.registers];
  def one($key): if has($key) then [".\($key)", $key, .[$key].registers] else empty end;
  list("proofs"), one("zeroLastSibling"), list("leafPowersOfTwo"), list("leafSeveralBits"),
    list("wrongMessage"), list("notCodeword"), list("wrongRoot"), one("twoLayer"),
    list("otherChain")
  | @tsv' "$vectors")
left_out=$(jq -er '.leftOut | join(", ")' "$vectors")
# The valid proofs and the one whose last sibling is zeros register, and nothing else does.
registering=$(printf '%s\n' "${entries[@]}" | grep -c $'\ttrue$')
[[ $registering -eq $((VALID_PROOFS + 1)) && ${#entries[@]} -ge 55 ]] ||
  die "the file of proofs has ${#entries[@]} requests, of which $registering register"

# A field of an entry of the file, without its 0x.
field() { # <entry> <field>
  local value
  value=$(jq -er "$1.$2" "$vectors")
  echo "${value#0x}"
}

# The input of the request of an entry, which is what a contract logs and queues after the
# sender: bls_pubkey (48) ‖ pq_data. For a builder pq_data is the XMSS key. A validator has 32
# more bytes after it, which the proof doesn't sign: the `pqData` of the entry.
input() { # <role> <entry>
  local more=""
  if [[ $1 == validator ]]; then
    more=$(field "$2" pqData)
  fi
  echo "$(field "$2" blsPubkey)$(field "$2" xmssPubkey)$more"
}

# The word in a storage slot of the contract of a role.
slot() { # <role> <slot>
  cast storage --rpc-url "$rpc" "${contract[$1]}" "$2"
}

declare -A sender nonce fee tail
for role in validator builder; do
  [[ $(cast code --rpc-url "$rpc" "${contract[$role]}") != 0x ]] ||
    die "the devnet has no code at ${contract[$role]}, the address of the $role contract"
  [[ $(slot "$role" "$SLOT_EXCESS") == "$PRE_FORK" ]] ||
    die "the excess slot of the $role contract doesn't hold PRE_FORK"
  [[ $(($(slot "$role" "$SLOT_COUNT"))) -eq $(($(slot "$role" "$QUEUE_TAIL"))) ]] ||
    die "the $role contract counts other requests than its queue has"
  tail[$role]=$(($(slot "$role" "$QUEUE_TAIL")))

  sender[$role]=$(cast wallet address --private-key "${key[$role]}")
  nonce[$role]=$(cast nonce --rpc-url "$rpc" "${sender[$role]}")
  # A call without calldata returns the fee of a request.
  fee[$role]=$(cast rpc --rpc-url "$rpc" eth_call "{\"to\":\"${contract[$role]}\"}" latest |
    jq -er . | cast to-dec)
done

# The transactions sent, and what has to come of each one: the record that the contract logs
# and queues, or nothing when the request has to revert.
tx_hash=()
tx_role=()
tx_name=()
tx_record=()

# Sends a request to the contract of a role, in a transaction that isn't waited for.
submit() { # <role> <name> <value> <request> <record>
  local hash
  hash=$(cast send --rpc-url "$rpc" --private-key "${key[$1]}" --nonce "${nonce[$1]}" \
    --gas-limit "$GAS_LIMIT" --value "$3" --async "${contract[$1]}" "$4")
  nonce[$1]=$((nonce[$1] + 1))
  tx_hash+=("$hash")
  tx_role+=("$1")
  tx_name+=("$2")
  tx_record+=("$5")
}

# The receipt of a transaction, once it is in a block.
receipt() { # <hash>
  local deadline=$((SECONDS + TIMEOUT)) json
  while :; do
    json=$(cast rpc --rpc-url "$rpc" eth_getTransactionReceipt "$1")
    [[ $json == null ]] || break
    ((SECONDS < deadline)) || die "the transaction $1 is in no block after $TIMEOUT s"
    sleep 2
  done
  echo "$json"
}

# Sends the request of an entry to the contract of a role, with a value. The contract has to
# queue it when `registers` is true, and to reject it otherwise.
request() { # <role> <entry> <name> <value> <registers>
  local bytes signature record=""
  bytes=$(input "$1" "$2")
  signature=$(field "$2" signature)
  if [[ $5 == true ]]; then
    record=0x${sender[$1]#0x}$bytes
  fi
  submit "$1" "$3" "$4" "0x$bytes$signature" "${record,,}"
}

# The requests go out in parts, and the ones of a part are in blocks before the next part.
settled=0
settle() {
  for ((; settled < ${#tx_hash[@]}; settled++)); do
    receipt "${tx_hash[settled]}" >/dev/null
  done
}
for i in "${!entries[@]}"; do
  IFS=$'\t' read -r entry name registers <<<"${entries[i]}"
  for role in validator builder; do
    request "$role" "$entry" "$name" "${fee[$role]}" "$registers"
  done
  (((i + 1) % PART)) || settle
done
# A proof that registers, with one wei less than the fee.
for role in validator builder; do
  request "$role" ".proofs[0]" "proofs 0 with less than the fee" "$((fee[$role] - 1))" false
done
settle
echo "sent ${#tx_hash[@]} requests"

# --- What came of them --------------------------------------------------------------------

declare -A queued rejected lowest highest
blocks=()
for i in "${!tx_hash[@]}"; do
  role=${tx_role[i]}
  what="${tx_name[i]} in the $role contract (transaction ${tx_hash[i]})"
  json=$(receipt "${tx_hash[i]}")
  status=$(jq -er .status <<<"$json")
  blocks+=("$(($(jq -er .blockNumber <<<"$json")))")

  if [[ -z ${tx_record[i]} ]]; then
    [[ $status == 0x0 ]] || die "$what didn't revert"
    rejected[$role]=$((${rejected[$role]:-0} + 1))
    continue
  fi

  [[ $status == 0x1 ]] || die "$what reverted"
  logs=$(jq -c '[.logs[] | {address: (.address | ascii_downcase), topics, data}]' <<<"$json")
  expected=$(jq -cn --arg address "${contract[$role],,}" --arg data "${tx_record[i]}" \
    '[{address: $address, topics: [], data: $data}]')
  [[ $logs == "$expected" ]] || die "$what logged $logs, and its record is $expected"

  # The item of the queue: the sender in a word, and then the input in words, the last one
  # with zeros after it.
  item=$((tail[$role] + ${queued[$role]:-0}))
  record=${tx_record[i]#0x}
  words=("000000000000000000000000${record:0:40}")
  bytes=${record:40}
  while ((${#bytes} % 64)); do
    bytes+="0"
  done
  for ((at = 0; at < ${#bytes}; at += 64)); do
    words+=("${bytes:at:64}")
  done
  [[ ${#words[@]} -eq ${item_slots[$role]} ]] || die "$what has a record of ${#words[@]} words"
  for j in "${!words[@]}"; do
    stored=$(slot "$role" "$((QUEUE_OFFSET + item_slots[$role] * item + j))")
    [[ $stored == "0x${words[j]}" ]] ||
      die "$what has $stored in slot $j of item $item of the queue, not 0x${words[j]}"
  done

  queued[$role]=$((${queued[$role]:-0} + 1))
  gas=$(($(jq -er .gasUsed <<<"$json")))
  [[ -n ${lowest[$role]:-} && ${lowest[$role]} -le $gas ]] || lowest[$role]=$gas
  [[ -n ${highest[$role]:-} && ${highest[$role]} -ge $gas ]] || highest[$role]=$gas
done

# Nothing else is in a queue, and no system call has run.
for role in validator builder; do
  [[ $(slot "$role" "$SLOT_EXCESS") == "$PRE_FORK" ]] ||
    die "the excess slot of the $role contract no longer holds PRE_FORK"
  [[ $(($(slot "$role" "$QUEUE_HEAD"))) -eq 0 ]] || die "the queue of the $role contract was read"
  for counter in "$SLOT_COUNT" "$QUEUE_TAIL"; do
    [[ $(($(slot "$role" "$counter"))) -eq $((tail[$role] + queued[$role])) ]] ||
      die "slot $counter of the $role contract isn't $((tail[$role] + queued[$role]))"
  done
done

# Every client has the blocks of the requests, so it executed them with the same result.
mapfile -t blocks < <(printf '%s\n' "${blocks[@]}" | sort -nu)
hash_of() { # <rpc> <block>
  cast block --rpc-url "$1" "$2" --field hash 2>/dev/null || true
}
deadline=$((SECONDS + TIMEOUT))
for block in "${blocks[@]}"; do
  hash=$(cast block --rpc-url "$rpc" "$block" --field hash)
  [[ $hash == 0x* ]] || die "${clients[0]} gives no hash for block $block"
  for i in "${!clients[@]}"; do
    until [[ $(hash_of "${rpcs[i]}" "$block") == "$hash" ]]; do
      ((SECONDS < deadline)) ||
        die "${clients[i]} doesn't have block $block of ${clients[0]}, $hash, after $TIMEOUT s"
      sleep 2
    done
  done
done

# The workflow copies the lines from here on to the summary of its job.
echo "registrations on a devnet:"
echo "  chain ID: $chain_id"
echo "  execution clients: ${clients[*]}"
echo "  genesis generator: $GENESIS_GENERATOR"
for role in validator builder; do
  echo "  $role contract: ${contract[$role]}"
  echo "    fee: ${fee[$role]} wei"
  echo "    queued: ${queued[$role]} requests, in ${lowest[$role]} to ${highest[$role]} gas"
  echo "    rejected: ${rejected[$role]} requests"
done
echo "  entries that the file of proofs leaves out for this chain: ${left_out:-none}"
echo "  blocks of the requests, on every client: ${blocks[*]}"
