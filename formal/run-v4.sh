#!/bin/sh
# Runs the wire 4.0 handshake models and saves each full output next to the
# models. The last line of an output is the result code: one letter per
# query in order (c confidentiality, a authentication), 0 holds, 1 attack
# found.
#
#   sh formal/run-v4.sh core        the core models (pqtg-v4-core*.vp)
#   sh formal/run-v4.sh full [n]    the full models (pqtg-v4-handshake*.vp),
#                                   n at a time (default 2)
#
# Core models take seconds; the ones expected to hold are also run with
# --saturate, which raises the number of sessions until the verdicts stop
# changing. Full models take 15 to 40 minutes each on a laptop and several
# gigabytes of memory each: four public values travel in their messages so
# that the attacker may replace them, and the search grows with each one.
set -eu
cd "$(dirname "$0")"
VERIFPAL="${VERIFPAL:-verifpal}"
export VERIFPAL

case "${1:-}" in
core)
  for m in pqtg-v4-core*.vp; do
    name=$(basename "$m" .vp)
    out="verifpal-output-v4${name#pqtg-v4}.txt"
    "$VERIFPAL" verify "$m" --result-code > "$out" 2>&1 || true
    printf '%s  %s\n' "$(tail -1 "$out")" "$m"
  done
  for name in pqtg-v4-core pqtg-v4-core-leak-qkd pqtg-v4-core-leak-kem \
      pqtg-v4-core-fs pqtg-v4-core-leak-kem-sk; do
    out="verifpal-output-v4${name#pqtg-v4}-saturate.txt"
    "$VERIFPAL" verify "$name.vp" --saturate --result-code > "$out" 2>&1 || true
    printf '%s  %s  (saturated)\n' "$(tail -1 "$out")" "$name.vp"
  done
  ;;
full)
  ls pqtg-v4-handshake*.vp | xargs -P "${2:-2}" -I{} sh -c '
    m="$1"
    name=$(basename "$m" .vp)
    out="verifpal-output-v4${name#pqtg-v4-handshake}.txt"
    [ "$name" = "pqtg-v4-handshake" ] && out="verifpal-output-v4.txt"
    "$VERIFPAL" verify "$m" --result-code > "$out" 2>&1 || true
    printf "%s  %s\n" "$(tail -1 "$out")" "$m"
  ' _ {}
  ;;
*)
  echo "usage: sh formal/run-v4.sh core | full [jobs]" >&2
  exit 2
  ;;
esac
