#!/bin/sh
# Downloads NIST's published cases into a directory OUTSIDE this repository, checks their SHA-256,
# runs them through PQTG's provider and checks the answers. Then alters one expected value per set
# and requires the check to notice. Never contacts NIST's ACVTS server.
#
#   tools/acvp-symmetric/run.sh <work directory>
set -eu
WORK=${1:?usage: run.sh <work directory>}
HERE=$(cd "$(dirname "$0")" && pwd)
COMMIT=c719d09ba78c58c8a2083f0967c23fafb2e088bc   # usnistgov/ACVP-Server, tag v1.1.0.44
SETS="SHA3-256-2.0 HMAC-SHA3-256-1.0 HMAC-SHA3-256-2.0"
CAVS=https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/mac/gcmtestvectors.zip
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)

# The crates under test are those the gateway locks.
for c in aes aes-gcm ctr ghash polyval hmac sha3 keccak digest paraxiom-pqc; do
  v() { awk -v c="$c" '$0=="name = \""c"\""{getline; print $3}' "$1" | tr -d '"' | sort; }
  v "$HERE/Cargo.lock" | while read -r x; do
    v "$HERE/../../Cargo.lock" | grep -qxF "$x" || { echo "$c $x is not the gateway's version"; exit 1; }
  done
done

get() { [ -f "$2" ] || curl -fsSL --proto '=https' -o "$2" "$1"; }
for s in $SETS; do
  mkdir -p "$WORK/$s"
  for f in prompt.json expectedResults.json; do
    get "https://raw.githubusercontent.com/usnistgov/ACVP-Server/$COMMIT/gen-val/json-files/$s/$f" "$WORK/$s/$f"
  done
done
mkdir -p "$WORK/cavs"
get "$CAVS" "$WORK/cavs/gcmtestvectors.zip"
( cd "$WORK" && shasum -a 256 -c "$HERE/SHA256SUMS" )
unzip -oq "$WORK/cavs/gcmtestvectors.zip" gcmEncryptExtIV256.rsp gcmDecrypt256.rsp -d "$WORK/cavs"
python3 -I "$HERE/gcm-from-cavs.py" "$WORK/cavs/gcmEncryptExtIV256.rsp" "$WORK/cavs/gcmDecrypt256.rsp" "$WORK/AES-GCM-CAVS"

cargo build --release --locked --manifest-path "$HERE/Cargo.toml"
BIN=$HERE/target/release/acvp-symmetric
one() {
  s=$1
  echo "== $s"
  "$BIN" answer "$WORK/$s/prompt.json" "$WORK/$s/response.json"
  "$BIN" check "$WORK/$s/response.json" "$WORK/$s/expectedResults.json"
  python3 -I - "$WORK/$s" <<'P'
import json, sys
d = sys.argv[1]
answered = {t["tcId"] for g in json.load(open(d + "/response.json"))[1]["testGroups"] for t in g["tests"]}
e = json.load(open(d + "/expectedResults.json"))
body = e[-1] if isinstance(e, list) else e
def flip(t):
    for k in ("tag", "md", "mac"):
        if t.get(k):
            t[k] = ("1" if t[k][0] == "0" else "0") + t[k][1:]
            return True
if not any(t["tcId"] in answered and flip(t) for g in body["testGroups"] for t in g["tests"]):
    sys.exit("nothing to alter")
json.dump(e, open(d + "/altered.json", "w"))
P
  set +e; "$BIN" check "$WORK/$s/response.json" "$WORK/$s/altered.json" >"$WORK/$s/altered.log"; r=$?; set -e
  if [ $r -eq 1 ] && grep -q "different 1," "$WORK/$s/altered.log"; then echo "  altered expected value: noticed"
  else echo "  altered expected value: NOT noticed"; exit 1; fi
}
# The sets do not depend on each other: run together, printed in order.
PIDS=
for s in AES-GCM-CAVS $SETS; do
  ( set -eu; one "$s" ) >"$WORK/$s.log" 2>&1 &
  PIDS="$PIDS $!"
done
BAD=0
for p in $PIDS; do wait "$p" || BAD=1; done
for s in AES-GCM-CAVS $SETS; do cat "$WORK/$s.log"; done
[ $BAD -eq 0 ] || { echo "A SET FAILED"; exit 1; }
echo "all sets passed"
