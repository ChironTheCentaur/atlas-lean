#!/bin/bash
# Planted defects for gen_data.py --formdatam: each must make the exact self-check FAIL (exit != 0 and the
# line 'SELF-CHECK FAILED'); the unplanted run must pass. usage: selftest_formdatam.sh DEP
DEP=$1; G=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); bad=0
run() { GEN_DATAM_PLANT=$1 python3 -I $G/gen_data.py $DEP/checker/marked $DEP/certificates/ladders/N$2/m$3.json \
  $G/sideconds_lad.json $2 $3 $T/x.lean X --formdatam > $T/log 2>&1; echo $?; }
for c in "none 22 6" "none 22 9" "none 23 5" "noshare 22 6" "noshare 22 9" "noshare 23 5" "nomean 22 6" "nomean 23 5" \
         "mom 22 6" "mom 23 5" "nodelta 22 9"; do
  set -- $c; rc=$(run $1 $2 $3); failed=$(grep -c 'SELF-CHECK FAILED' $T/log)
  if [ $1 = none ]; then want=pass; [ $rc = 0 ] && [ $failed = 0 ] && got=pass || got=fail
  else want=fail; [ $rc != 0 ] && [ $failed = 1 ] && got=fail || got=pass; fi
  echo "plant=$1 N$2 m$3 rc=$rc want=$want got=$got"; [ $want = $got ] || bad=1
done
rm -rf $T; [ $bad = 0 ] && echo SELFTEST_FORMDATAM_OK || { echo SELFTEST_FORMDATAM_BAD; exit 1; }
