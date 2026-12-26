#!/bin/bash
# Planted controls for collect.py on a split chart: test_collect_split.sh <jaswal-sp4-data dir> <file> <expect.tsv> <chart> <split out dir>
# <chart> must be split on this checkout and built by split/build_split.py into <split out dir>. The bundle is the file's
# real per-file bundle with <chart>'s entry swapped for the split build. Clean copy -> COLLECT_OK; each plant -> COLLECT_BAD.
set -u
J=$1; F=$2; E=$3; c=$4; SO=$5; C=$(dirname "$0")/collect.py; T=$(mktemp -d); fail=0
mk() { rm -rf $T/s $T/x; mkdir -p $T/s/ordinary-oleans-B $T/x; tar xzf $J/ordinary-oleans-B/$F.tgz -C $T/x; cp $T/x/$c.tgz $T/orig.tgz; cp $T/x/$c.done $T/orig.done; cp $SO/$c.tgz $SO/$c.done $T/x/; }
pack() { ( cd $T/x && sha256sum *.tgz > $T/s/ordinary-oleans-B/$F.sha256 && tar czf $T/s/ordinary-oleans-B/$F.tgz *.tgz *.done ); }
run() { out=$(python3 -I $C $F $T/s --expect $E --dry 2>&1); echo "$out" | head -2 | sed "s|$T|T|g" | sed "s/^/   /"; }
expect() { if echo "$out" | grep -q "$1"; then echo "PASS $2"; else echo "FAIL $2"; fail=1; fi; }
ed() { python3 -c "import json;p='$T/x/$c.done';d=json.load(open(p));$1;open(p,'w').write(json.dumps(d)+'\n')"; }
mk; pack; run; expect "^COLLECT_OK" "clean copy (split chart)"
mk; cp $T/orig.tgz $T/x/$c.tgz; cp $T/orig.done $T/x/$c.done; pack; run; expect "src sha" "unsplit build of a chart split on this checkout"
mk; ed "del d['mods']['${c}_K_hchk']"; pack; run; expect "module set" "one module left out of the record"
mk; ed "d['mods']['${c}_P1'][0]='3'*64"; pack; run; expect "sub-module src" "a module built from another source"
mk; ed "d['mods']['${c}_P1'][1]='4'*64"; pack; run; expect "olean sha" "a module olean not the one recorded"
mk; mkdir -p $T/y; tar xzf $T/x/$c.tgz -C $T/y; find $T/y -name "${c}_K_hG.olean" -delete; ( cd $T/y && tar czf $T/x/$c.tgz $(cd $T/y && find MathlibExt -type f) ); pack; run; expect "olean sha" "a module olean missing from the tarball"
rm -rf $T; [ $fail -eq 0 ] && echo "COLLECT_SPLIT_PLANTS_OK" || { echo "COLLECT_SPLIT_PLANTS_FAIL"; exit 1; }
