#!/usr/bin/env bash
# Print the proof state after each line of the proofs in a Rocq file: what
# VsRocq's goals panel shows as you step. Used by the /walkthrough Claude Code
# skill, and handy on its own.
#
#   tools/proof-states.sh FILE [NAME]
#
# FILE is a .v file listed in _CoqProject; NAME, if given, limits the output
# to the proof of that Lemma, Theorem, Example, ... Run it from anywhere in
# the repository. Without `rocq` on the PATH, it runs itself in the
# minilang-rocq Docker image (see the README's Quick start to build it).
#
# How it works: it copies FILE to a temporary directory and, on every line
# inside a proof (from `Proof.` up to `Qed.`, `Defined.`, `Admitted.` or
# `Abort.`) whose text ends with a period, appends ` Redirect "<line>" Show.`
# to the same line, so Rocq writes the state after that line to its own file
# and error messages keep the original line numbers. A line ending inside a
# comment gets the command inside the comment too, where it does nothing, so
# that line prints no state. If the proof is broken, the states up to the
# error are printed, then Rocq's error.
set -euo pipefail

usage() { echo "usage: tools/proof-states.sh FILE [NAME]" >&2; exit 2; }
[ $# -ge 1 ] && [ $# -le 2 ] || usage

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
file="$1"; name="${2:-}"
case "$file" in /*) ;; *) file="$PWD/$file" ;; esac
[ -f "$file" ] || { echo "proof-states: no such file: $1" >&2; exit 2; }
rel="${file#"$root"/}"

if ! command -v rocq >/dev/null 2>&1; then
  command -v docker >/dev/null 2>&1 \
    || { echo "proof-states: need rocq or docker on the PATH" >&2; exit 2; }
  exec docker run --rm --platform linux/amd64 -v "$root":/workdir minilang-rocq \
    tools/proof-states.sh "$rel" ${name:+"$name"}
fi

# Compile the files FILE imports; -k so a broken FILE still leaves the
# others compiled.
make -s -k -C "$root" >/dev/null 2>&1 || true

# The load path from _CoqProject (-Q/-R lines), with absolute directories.
flags=()
while read -r opt dir lib _; do
  case "$opt" in -Q|-R) flags+=("$opt" "$root/$dir" "$lib") ;; esac
done < "$root/_CoqProject"

tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
base="$(basename "$file")"

# Run awk in $tmp: it writes its outputs to the current directory.
(cd "$tmp" && awk -v want="$name" '
  match($0, /^[[:space:]]*(Lemma|Theorem|Example|Corollary|Fact|Remark|Proposition|Definition|Fixpoint|Instance)[[:space:]]+[A-Za-z_][A-Za-z0-9_'"'"']*/) {
    split(substr($0, RSTART, RLENGTH), w, /[[:space:]]+/); cur = w[length(w)]
  }
  /^[[:space:]]*(Qed|Defined|Admitted|Abort)\./ { inproof = 0 }
  /^[[:space:]]*Proof\./ { inproof = 1 }
  {
    line = $0
    if (inproof && (want == "" || want == cur) && line ~ /\.[[:space:]]*$/) {
      line = line " Redirect \"L" NR "\" Show."
      print NR > "lines.txt"
    }
    print line > "'"$base"'"
  }
' "$file")

if [ ! -s "$tmp/lines.txt" ]; then
  echo "proof-states: no proof lines found in $rel${name:+ for $name}" >&2
  exit 1
fi

status=0
(cd "$tmp" && rocq compile -q -output-directory "$tmp" "${flags[@]}" "$base" >compile.log 2>&1) || status=$?

while read -r n; do
  [ -f "$tmp/L$n.out" ] || continue
  printf '=== %s:%s  %s\n' "$rel" "$n" "$(sed -n "${n}p" "$file" | sed 's/^[[:space:]]*//')"
  cat "$tmp/L$n.out"
  echo
done < "$tmp/lines.txt"

if [ "$status" -ne 0 ]; then
  echo "=== Rocq stopped with an error:"
  sed -e "s|\"\(\./\)\{0,1\}$base\"|\"$rel\"|" -e "s|$tmp/||g" "$tmp/compile.log"
  exit 1
fi
