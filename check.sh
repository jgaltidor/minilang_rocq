#!/bin/sh
# Check every proof with Rocq: compile every file listed in _CoqProject (the
# core files, the examples and the exercise), then run Print Assumptions on
# every Lemma, Theorem and Example, and fail if any relies on an axiom or on
# Admitted. The exercise starter is compiled but not checked for assumptions,
# since it is meant to be left Admitted until a student fills it in.
# Exits non-zero if Rocq rejects anything.
set -eu
cd "$(dirname "$0")"

make || { echo "rocq-check: FAILED" >&2; exit 1; }

files="theories/*.v examples/*.v exercises/numsubtype/NumSubtypeSolution.v"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Map a file to its logical module name, as in _CoqProject.
module() {
  case "$1" in
    theories/*) echo "MiniLang.$(basename "$1" .v)" ;;
    examples/*) echo "MiniLang.Examples.$(basename "$1" .v)" ;;
    exercises/numsubtype/*) echo "NumSubtype.$(basename "$1" .v)" ;;
  esac
}

{
  for f in $files; do echo "Require $(module "$f")."; done
  for f in $files; do
    m=$(module "$f")
    grep -oE '^(Lemma|Theorem|Example)[[:space:]]+[A-Za-z0-9_'"'"']+' "$f" |
      awk -v m="$m" '{ print "Print Assumptions " m "." $2 "." }'
  done
} > "$tmp/Assumptions.v"

rocq c $(grep -E '^-Q' _CoqProject | tr '\n' ' ') "$tmp/Assumptions.v" > "$tmp/out.txt"

checked=$(grep -c '^Print Assumptions' "$tmp/Assumptions.v")
closed=$(grep -c '^Closed under the global context' "$tmp/out.txt" || true)
if [ "$closed" -ne "$checked" ]; then
  cat "$tmp/out.txt"
  echo "rocq-check: FAILED: $((checked - closed)) of $checked results rely on axioms or Admitted (see above)" >&2
  exit 1
fi
echo "rocq-check: all files OK ($checked results checked, none relies on an axiom or Admitted)"
