#!/bin/bash
# Stage the committed c26 cover-check modules (scripts/rounding_search/C26, outside every Lake library)
# INTO the MathlibExt library, the way C18 lives there, so WantedExt may import C26.Cover (check_axioms.lean
# mayImport forbids WantedExt -> MathlibExtTest). The only change is the module prefix
#   MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26 -> MathlibExt.(same).C26
# in imports and the namespace (every occurrence of MathlibExtTest in these files is that prefix).
# Checks the committed copy against C26.SHA256SUMS first and the staged copy against C26_LIB.SHA256SUMS.
# The staged directory is gitignored. Run from the repository root.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
OLD=MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
NEW=MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26
MP=${NEW//.//}
(cd "$HERE/C26" && sha256sum --quiet -c "$HERE/C26.SHA256SUMS")
n=$(grep -ho 'MathlibExtTest[A-Za-z0-9_.]*' "$HERE"/C26/* | grep -vc "^$OLD" || true)
[ "$n" = 0 ] || { echo "unexpected MathlibExtTest names in the C26 modules: $n"; exit 3; }
mkdir -p "$MP"
for f in "$HERE"/C26/*; do sed "s/${OLD//./\\.}/$NEW/g" "$f" > "$MP/$(basename "$f")"; done
(cd "$MP" && sha256sum --quiet -c "$HERE/C26_LIB.SHA256SUMS")
echo "staged $(ls "$MP" | wc -l) files at $MP, identical to C26_LIB.SHA256SUMS"
