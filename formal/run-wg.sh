#!/bin/sh
# Runs the models of the "pqwg" family (the gateway gives WireGuard its
# preshared key) and saves each full output next to the models. The last line
# of an output is the result code: one letter per query in order (c
# confidentiality, a authentication), 0 holds, 1 attack found.
#
#   sh formal/run-wg.sh            every model, 2 sessions per principal
#   sh formal/run-wg.sh saturate   the nine expected to hold, with --saturate
#                                  (more sessions until the verdicts stop
#                                  changing)
#
# A few seconds each on a laptop. The variants are written from the three
# base models by make-wg-variants.py; run it first after changing a base.
# Results: WIREGUARD-KEY-RESULTS-2026-12-09.md.
set -eu
cd "$(dirname "$0")"
VERIFPAL="${VERIFPAL:-verifpal}"
one() {  # model, extra flag, suffix of the output's name
  name=$(basename "$1" .vp)
  out="verifpal-output-wg-${name#pqwg-}$3.txt"
  "$VERIFPAL" verify "$1" $2 --result-code > "$out" 2>&1 || true
  printf '%s  %s%s\n' "$(tail -1 "$out")" "$1" "$3"
}
case "${1:-}" in
"")
  for m in pqwg-*.vp; do one "$m" "" ""; done ;;
saturate)
  for m in pqwg-wireguard-psk pqwg-wireguard-psk-dh-later pqwg-wireguard-psk-dh-now pqwg-handoff \
      pqwg-handoff-ids-later pqwg-joined pqwg-joined-harvest pqwg-joined-dh-now pqwg-joined-kem-broken; do
    one "$m.vp" "--saturate" "-saturate"
  done ;;
*) echo "usage: sh formal/run-wg.sh [saturate]" >&2; exit 2 ;;
esac
