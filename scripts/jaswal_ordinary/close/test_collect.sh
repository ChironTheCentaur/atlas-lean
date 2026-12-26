#!/bin/bash
# Planted controls for collect.py, built from a real per-file bundle: test_collect.sh <jaswal-sp4-data dir> <file> <expect.tsv>
# The clean copy must give COLLECT_OK; each plant must give COLLECT_BAD with its own reason.
set -u
J=$1; F=$2; E=$3; C=$(dirname "$0")/collect.py; T=$(mktemp -d); fail=0
mk() { rm -rf $T/s; mkdir -p $T/s/ordinary-oleans-B $T/x; rm -rf $T/x/*; tar xzf $J/ordinary-oleans-B/$F.tgz -C $T/x; }
pack() { ( cd $T/x && sha256sum *.tgz > $T/s/ordinary-oleans-B/$F.sha256 && tar czf $T/s/ordinary-oleans-B/$F.tgz *.tgz *.done ); }
run() { out=$(python3 -I $C $F $T/s --expect $E --dry 2>&1); echo "$out" | head -2 | sed "s|$T|T|g" | sed "s/^/   /"; }
expect() { if echo "$out" | grep -q "$1"; then echo "PASS $2"; else echo "FAIL $2"; fail=1; fi; }
c=$(cd $J && tar tzf ordinary-oleans-B/$F.tgz | grep '\.tgz$' | head -1); c=${c%.tgz}
mk; pack; run; expect "^COLLECT_OK" "clean copy"
mk; python3 -c "import json,sys;p='$T/x/$c.done';d=json.load(open(p));d['engine']='0'*64;open(p,'w').write(json.dumps(d)+'\n')"; pack; run; expect "engine 0000" "engine-A/other engine marker"
mk; python3 -c "import json,sys;p='$T/x/$c.done';d=json.load(open(p));d['src']='1'*64;open(p,'w').write(json.dumps(d)+'\n')"; pack; run; expect "src sha" "marker for another source"
mk; python3 -c "import json,sys;p='$T/x/$c.done';d=json.load(open(p));d['olean']='2'*64;open(p,'w').write(json.dumps(d)+'\n')"; pack; run; expect "olean sha" "olean not the one recorded"
mk; ( cd $T/x && sha256sum *.tgz > $T/s/ordinary-oleans-B/$F.sha256 ); echo junk >> $T/x/$c.tgz; ( cd $T/x && tar czf $T/s/ordinary-oleans-B/$F.tgz *.tgz *.done ); run; expect "tgz sha mismatch" "tampered chart tarball"
mk; mkdir -p $T/y && echo x > $T/y/evil && tar czf $T/x/$c.tgz -C $T/y evil; pack; run; expect "refused member" "member outside the chart path"
mk; rm $T/x/$c.tgz $T/x/$c.done; pack; run; expect "missing 1" "one chart missing"
rm -rf $T; [ $fail -eq 0 ] && echo "COLLECT_PLANTS_OK" || { echo "COLLECT_PLANTS_FAIL"; exit 1; }
