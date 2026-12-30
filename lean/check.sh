#!/bin/sh
# Builds the Lean files, checks that every file under PQTGProofs/ is part of
# the build, and prints the number of theorems each file declares.
# Run from anywhere: sh lean/check.sh
set -eu
cd "$(dirname "$0")"

missing=0
for f in PQTGProofs/*.lean; do
  m=$(basename "$f" .lean)
  if ! grep -q "^import PQTGProofs\.$m\$" PQTGProofs.lean; then
    echo "not imported by PQTGProofs.lean, so never built: $f" >&2
    missing=1
  fi
done
[ "$missing" -eq 0 ] || exit 1

# The build runs Audit.lean, which fails if a theorem rests on more than
# Lean's own axioms.
lake build

total=0
for f in PQTGProofs/*.lean; do
  n=$(grep -c '^theorem ' "$f" || true)
  total=$((total + n))
  printf '%4d  %s\n' "$n" "$f"
done
printf '%4d  total\n' "$total"
