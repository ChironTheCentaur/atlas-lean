#!/usr/bin/env bash
# Copy the committed captureA per-row modules into the (gitignored) Lake path for a kernel run.
# They live under scripts/ so default and CI builds never compile them (~2.5 CPU-h of kernel work).
# Usage: scripts/capture_a/stage_rows_a.sh   (from the repository root), then
#   lake build MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.CaptureA
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
dst="MathlibExt/Geometry/SpherePackingDimensionFour/Capture/RowsA"
(cd "$here/RowsA" && sha256sum --quiet -c ../ROWS_A.SHA256SUMS)
want=$(wc -l < "$here/ROWS_A.SHA256SUMS"); have=$(ls "$here/RowsA"/*.lean | wc -l)
[ "$want" = "$have" ] || { echo "FAIL: $have files, sums list $want"; exit 1; }
mkdir -p "$dst"
cp -p "$here/RowsA"/*.lean "$dst/"
(cd "$dst" && sha256sum --quiet -c "$here/ROWS_A.SHA256SUMS")
echo "staged $have modules into $dst (sha256 bound to ROWS_A.SHA256SUMS)"
