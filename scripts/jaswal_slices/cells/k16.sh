#!/usr/bin/env bash
# k16.sh SLICE [--wrap] FILE...: on a degree-16 slice (D16), point generated files at the degree-16 add-on
# (T2a/FastFEx16, T2a/FExBridge16, T2f/CellCharts16; scripts/jaswal_slices/k16/use_k16.py from #1284). Other slices:
# no-op. Without --wrap every file must then use a K16 name (an unconverted file would build against B's k <= 15
# tables, which a degree-16 slice's Tab already refuses); thin wrappers cite their host and may use none.
SL=$1; shift; W=0; [ "${1:-}" = --wrap ] && { W=1; shift; }
echo "$SL" | grep -qE "^(${D16:-S2355|S2385|S2400|S2420|S2430|S2440})$" || exit 0
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
python3 -I "$ROOT/scripts/jaswal_slices/k16/use_k16.py" "$ROOT" "$@" > /dev/null || { echo "k16: use_k16.py failed on $*"; exit 1; }
[ $W = 1 ] && exit 0
for f; do grep -q 'K16\b' "$f" || { echo "k16: $f uses no K16 name"; exit 1; }; done
