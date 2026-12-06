#!/usr/bin/env bash
# Write vectors/SHA256SUMS, or check it.
#
#     xmss/sums.sh
#     xmss/sums.sh --check
#
# SHA256SUMS has the SHA-256 of every other file of vectors/, in the order of their paths, in
# the format of `sha256sum`. So whoever copies the vectors can check the copy, from inside it,
# with `sha256sum -c SHA256SUMS`. The sums say that a copy is whole. They don't say that it is
# the last one, so a copy also records the commit it was made from.
#
# With --check, it writes nothing. It fails on a file whose sum differs, on a file that the
# list doesn't have, and on a line of the list with no file. CI runs it.
#
# It is a script because the generator has no SHA-256: leanVM's crates hash with Keccak, and
# the generator has no other dependency.
#
# A directory can be given after the flag, to write or check the sums of a copy. It needs the
# `sha256sum` and the `find` of GNU.
set -euo pipefail

usage() {
  echo "usage: $0 [--check] [<directory of the vectors>]" >&2
  exit 2
}

die() {
  echo "error: $*" >&2
  exit 1
}

here=$(cd "$(dirname "$0")" && pwd)
check=false
if [[ ${1:-} == --check ]]; then
  check=true
  shift
fi
[[ $# -le 1 && ${1:-} != -* ]] || usage
vectors=${1:-$here/../vectors}
list=SHA256SUMS

command -v sha256sum >/dev/null || die "no sha256sum"
[[ -d $vectors ]] || die "no directory $vectors"
cd "$vectors"
vectors=$(pwd)

# A path with a newline or a backslash has another form in the output of sha256sum, and no
# vector has one.
if find . -type f \( -name $'*\n*' -o -name '*\\*' \) | grep -q .; then
  die "a file of $vectors has a newline or a backslash in its name"
fi

# The sums of every file but the list, in the order of the bytes of their paths.
sums() {
  find . -type f ! -path "./$list" -printf '%P\0' | LC_ALL=C sort -z | xargs -0 -r sha256sum --
}

if ! $check; then
  sums >"$list"
  echo "wrote the sums of $(wc -l <"$list") files to $vectors/$list"
  exit 0
fi

[[ -f $list ]] || die "no $list in $vectors"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
sums >"$work/sums"
[[ -s $work/sums ]] || die "no files in $vectors"

# The list has to be those sums byte for byte: each file once, with its sum, in the order of
# the paths. In the lines that differ, `-` is what the list has and `+` what the files give.
cmp -s "$work/sums" "$list" || {
  diff -u "$list" "$work/sums" || true
  die "$vectors/$list isn't the sums of the files: run xmss/sums.sh"
}
echo "$vectors/$list has the sums of the $(wc -l <"$list") other files"
