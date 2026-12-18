#!/bin/bash
# Generate the cover-check modules of c18 or c26 from the deposit, check them against the
# committed SHA256SUMS, and (optionally) build them.
#   make_cover.sh TAG CERTDIR [WORKERS]
# TAG = c18 | c26; CERTDIR = .../sphere-packing-dimension-4-data/certificates/stability/TAG
# Run from the repository root. Needs python3 with numpy. WORKERS > 0 builds with runmods_r3.py.
set -euo pipefail
TAG=$1; CERT=$2; WORKERS=${3:-0}
case $TAG in
  c18) EN=18; ED=100; UP=C18; LIB=MathlibExt;;
  c26) EN=13; ED=50; UP=C26; LIB=MathlibExtTest;;
  *) echo "TAG?"; exit 2;;
esac
HERE=$(cd "$(dirname "$0")" && pwd)
MP=$LIB/Geometry/SpherePackingDimensionFour/RoundingSearch/$UP
GEN=$(mktemp -d)
for k in 2 3 4 5 6 7 8 9 10 11 12; do
  python3 -I "$HERE/gen_r3.py" "$CERT" $EN $ED $k "$GEN" ${TAG}_L$(printf %02d $k) | tail -c 300
done
python3 -I "$HERE/mkmods_r3.py" "$GEN" $TAG $EN $ED "$CERT" . "$MP"
if (cd "$MP" && sha256sum --quiet -c "$HERE/$UP.SHA256SUMS"); then
  echo "MODULES IDENTICAL to $UP.SHA256SUMS"
else
  echo "WARNING: modules differ from $UP.SHA256SUMS (another numpy/LAPACK can pick other thresholds;"
  echo "the kernel run still checks every certificate, but report the difference)"
fi
rm -rf "$GEN"
if [ "$WORKERS" -gt 0 ]; then
  python3 -I "$HERE/runmods_r3.py" . "$MP" "${MP//\//.}" "$WORKERS" "$TAG.build.log"
fi
