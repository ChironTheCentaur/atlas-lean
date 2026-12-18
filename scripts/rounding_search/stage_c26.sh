#!/bin/bash
# Copy the committed c26 cover-check modules (scripts/rounding_search/C26, outside every Lake
# library, so the default and CI builds never compile them) to their module path under
# MathlibExtTest, and check both copies against C26.SHA256SUMS. Then build with
#   python3 -I scripts/rounding_search/runmods_r3.py . "$MP" "${MP//\//.}" WORKERS c26.build.log
# Run from the repository root. Remove the staged copy before committing anything else.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
MP=MathlibExtTest/Geometry/SpherePackingDimensionFour/RoundingSearch/C26
(cd "$HERE/C26" && sha256sum --quiet -c "$HERE/C26.SHA256SUMS")
mkdir -p "$MP"
cp "$HERE"/C26/* "$MP"/
(cd "$MP" && sha256sum --quiet -c "$HERE/C26.SHA256SUMS")
echo "staged $(ls "$MP" | wc -l) files at $MP, identical to C26.SHA256SUMS"
