#!/bin/bash
# close.sh MOD : rerun driver (retries failed charts), emit dispatches, Closed module, build, axioms
set -u; M=$1; cd /home/user/work
export LEAN_LOCK=/tmp/claude-0/leanlock PROBE_LOCK=/tmp/claude-0/probelock
python3 driver.py $M >> logs/drv_$M.log 2>&1
P=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Triples.$M; D=/home/user/atlas-lean/$(echo $P | tr . /)
REL=$(awk -v m=$M '$1==m{print $2}' files.tsv); SHA=$(sha256sum /home/user/dep/dl/sphere-packing-dimension-4-data/certificates/$REL | cut -c1-64)
nbad=$(python3 -c "
import json,sys
st={}
for l in open('/mnt/project-files/board-1215-sidework/JASWAL-FINISH/runs/$M/state.jsonl'):
    r=json.loads(l)
    if r.get('step')=='build': st[r['cid']]=r.get('ok')
print(sum(1 for v in st.values() if not v))")
echo "$M failed builds: $nbad"; [ "$nbad" = 0 ] || exit 1
for t in $(python3 -c "import sys;sys.argv=['x','$M'];exec(open('driver.py').read().split('TYPES =')[0]);print(' '.join(file_types('$M')))"); do
  T=$(echo $t | tr a-z A-Z)
  python3 /mnt/project-files/board-1215-sidework/JASWAL-FINISH/generators/gen_dispatch.py emit $t $D/$T.lean D4Packing.CasePairs.T2b.Triples.$M.$T D4Packing.CasePairs.T2b.Triples.$M $M sys_$M b_$M w_$M $P $REL $SHA
done
python3 /home/user/atlas-lean/scripts/jaswal_t2b/gen_certs.py /home/user/atlas-lean $M both
# one module per lake call: dispatches in one call build in parallel and can exhaust memory
for t in $(python3 -c "import sys;sys.argv=['x','$M'];exec(open('driver.py').read().split('TYPES =')[0]);print(' '.join(file_types('$M')))"); do
  bash bmod.sh $P.$(echo $t | tr a-z A-Z)
done
bash bmod.sh MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Certs.$M
bash bmod.sh MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.$M
cd /home/user/atlas-lean; printf 'import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Closed.%s\n#print axioms D4Packing.CasePairs.T2b.chordCert_%s\n' $M $M > /tmp/claude-0/ax_$M.lean
PATH=$HOME/.elan/bin:$PATH flock $LEAN_LOCK lake env lean /tmp/claude-0/ax_$M.lean > /home/user/work/logs/ax_$M.txt 2>&1
cat /home/user/work/logs/ax_$M.txt
