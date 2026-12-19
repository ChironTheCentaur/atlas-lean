#!/usr/bin/env bash
# Copy the committed mixedA/mixedB row modules into the (gitignored) Lake paths for a kernel run.
# They live under scripts/ so default and CI builds never compile them (~1 day of serial kernel work).
# Usage: scripts/mixed_rows/stage_mixed_rows.sh   (from the repository root), then
#   lake build MathlibExtTest.Geometry.SpherePackingDimensionFour.Reduction.Mixed
#   lake build MathlibExtTest.Geometry.SpherePackingDimensionFour.Reduction.MixedB
# Build with one heavy Lean process at a time (modules peak at up to 13 GB).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
lib="MathlibExt/Geometry/SpherePackingDimensionFour/Reduction"
tst="MathlibExtTest/Geometry/SpherePackingDimensionFour/Reduction"
(cd "$here" && sha256sum --quiet -c ROWS.SHA256SUMS)
want=$(sort <(cut -c67- "$here/ROWS.SHA256SUMS"))
have=$(cd "$here" && find Reduction Test -type f | sort)
[ "$want" = "$have" ] || { echo "FAIL: files differ from ROWS.SHA256SUMS:"; comm -3 <(echo "$want") <(echo "$have"); exit 1; }
cp -pr "$here/Reduction/." "$lib/"
cp -p "$here/Test/"*.lean "$tst/"
(cd "$here" && while read -r h p; do
   case $p in Reduction/*) d="$OLDPWD/$lib/${p#Reduction/}";; Test/*) d="$OLDPWD/$tst/${p#Test/}";; esac
   [ "$(sha256sum < "$d" | cut -c1-64)" = "$h" ] || { echo "FAIL: staged $d differs"; exit 1; }
 done < ROWS.SHA256SUMS)
echo "staged $(echo "$have" | wc -l) files into $lib and $tst (sha256 bound to ROWS.SHA256SUMS)"
