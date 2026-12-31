#!/bin/bash
# ir_stub.sh ROOT: empty every ROOT/.lake/build/ir/**/*.c that has its .c.hash beside it (12-29, c2820 final assembly:
# the cells' ir/*.c are ~70% of a 120-170 GB .lake). Lake (v4.36) takes a module as up to date from its trace and the
# .hash files, not from the .c bytes, so downstream builds and `lake build --no-build` still accept the cells. A
# REMOVED .c (or .c.hash) makes Lake rebuild the module: never delete them, only empty them. .olean/.ilean are untouched
# and are checked unchanged (sha256 before = after). The .c files are only used to link executables; this library has none.
# Prints "IRSTUB n bytes_freed" and exits 0, or "IRSTUB FAIL ..." with exit 1.
set -u
R=$1; I=$R/.lake/build/ir; L=$R/.lake/build/lib
[ -d "$I" ] || { echo "IRSTUB FAIL no $I"; exit 1; }
b0=$(find "$L" -name '*.olean' -o -name '*.ilean' 2>/dev/null | sort | xargs -r sha256sum | sha256sum)
n=0; fr=0
while IFS= read -r -d '' c; do
  [ -f "$c.hash" ] || continue
  s=$(stat -c %s "$c"); [ "$s" -gt 0 ] || continue
  : > "$c" || { echo "IRSTUB FAIL write $c"; exit 1; }
  n=$((n + 1)); fr=$((fr + s))
done < <(find "$I" -name '*.c' -print0)
b1=$(find "$L" -name '*.olean' -o -name '*.ilean' 2>/dev/null | sort | xargs -r sha256sum | sha256sum)
[ "$b0" = "$b1" ] || { echo "IRSTUB FAIL olean/ilean changed"; exit 1; }
echo "IRSTUB $n $fr"
