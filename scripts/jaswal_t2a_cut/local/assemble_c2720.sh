#!/bin/bash
# c2720 final assembly: restore every cloud cell, build the 8 triple-row modules, audit their axioms (with a red plant).
#
# usage: ATL=<atlas-lean checkout> JSD=<jaswal-sp4-data checkout of claude/project-thread-sgoqlv> bash assemble_c2720.sh
#   ATL must be on claude/project-thread-sgoqlv at this kit's commit or a descendant, with engine B (check_engine.py
#   prints ENGINE_B_OK) and the machine's own three-sweep cells built in it (their .lean sources and outputs in place).
#   JSD/c2720/cells-v2/<F>/<T>/{<cid>.done,mods/<cid>.tgz} = cloud cell records + sources (sha256 in each .done);
#   JSD/c2720/out/<F>/<T>/<cid>.tgz[.pNN] = their build outputs (gen/pack_out.sh).
# Steps (each must pass, else exit 1):
#   1. restore_out.py per file: every cloud .done gets sha-checked sources + outputs, and lake build --no-build of its
#      top module must report up to date (no cell is rebuilt).
#   2. gen_rows.py --check-only per file and type: every cell module of the cut table has an .olean (cloud + local).
#   3. the 8 committed Rows<T>.lean must equal what gen_rows.py writes now (byte compare), then lake build them.
#   4. axiom audit (scratch/AuditC2720.lean, #print axioms of each `row`): every row's axioms within
#      {propext, Classical.choice, Quot.sound}, and exactly 8 rows reported. The exit code of lean is NOT used.
#   5. plant: a copy of le Rows111 with its first cell proof replaced by `sorry` (module RowsPlant, deleted after) must
#      make the audit report sorryAx for it. A green audit counts only if the plant is red.
# Logs: $LOG (default ./assemble_c2720.log). Prints PASS or FAIL <step> as its last line.
set -u
ATL=${ATL:?}; JSD=${JSD:?}; LOG=${LOG:-$PWD/assemble_c2720.log}
G=$(cd "$(dirname "$0")" && pwd)
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.Triples
BD=$ATL/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2a/Triples
export ATL NO_STATE_COPY=1
fail() { echo "FAIL $1" | tee -a $LOG; exit 1; }
: > $LOG
cd $ATL || fail cd
# 1
for F in le ge; do
  python3 -I $G/restore_out.py $F $JSD/c2720/cells-v2/$F $JSD/c2720/out/$F >> $LOG 2>&1 || {
    # cells whose outputs are local (three-sweep cells built here) have no tar: NOOUT is fine only for those
    bad=$(grep -E ' (STALE|SHA|NOTB)$' $LOG | wc -l); [ "$bad" = 0 ] || fail "restore $F"; }
done
# NOOUT lines must be exactly the cells that already have a local .olean
for c in $(grep ' NOOUT$' $LOG | awk '{print $1}'); do
  ls $ATL/.lake/build/lib/lean/${B//.//}/F27_20_*/K${c#T}.olean >/dev/null 2>&1 || fail "no outputs anywhere for $c"
done
# 2 + 3
for F in le ge; do for T in 000 001 011 111; do
  FILE=$F python3 -I $G/gen_rows.py $T /tmp/rows_check.lean --check-only >> $LOG 2>&1 || fail "missing cells $F $T"
  FILE=$F python3 -I $G/gen_rows.py $T /tmp/rows_now.lean >> $LOG 2>&1 || fail "gen_rows $F $T"
  cmp -s /tmp/rows_now.lean $BD/F27_20_$F/Rows$T.lean || fail "Rows$T.lean of $F differs from gen_rows output"
done; done
MODS=""; for F in le ge; do for T in 000 001 011 111; do MODS="$MODS $B.F27_20_$F.Rows$T"; done; done
lake build $MODS >> $LOG 2>&1 || fail "build rows"
# 4
mkdir -p scratch
audit() {  # $1 = extra module (or empty); writes scratch/AuditC2720.out
  { for m in $MODS $1; do echo "import $m"; done
    for F in le ge; do for T in 000 001 011 111; do echo "#print axioms D4Packing.CasePairs.T2a.Triples.F27_20_$F.Rows$T.row"; done; done
    [ -n "$1" ] && echo "#print axioms D4Packing.CasePairs.T2a.Triples.F27_20_le.RowsPlant.row"; } > scratch/AuditC2720.lean
  lake env lean scratch/AuditC2720.lean > scratch/AuditC2720.out 2>&1
}
audit ""
cat scratch/AuditC2720.out >> $LOG
python3 -I - scratch/AuditC2720.out <<'E' || fail "axiom audit"
import re, sys
t = open(sys.argv[1]).read()
hits = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", t)
ok = {'propext', 'Classical.choice', 'Quot.sound'}
rows = [n for n, _ in hits if n.endswith('.row')]
bad = [(n, a) for n, a in hits if not set(x.strip() for x in a.split(',') if x.strip()) <= ok]
print('AUDIT rows', len(rows), 'bad', bad)
sys.exit(0 if len(rows) == 8 and len(set(rows)) == 8 and not bad and 'error' not in t else 1)
E
# 5
P=$BD/F27_20_le/RowsPlant.lean
python3 -I - $BD/F27_20_le/Rows111.lean $P <<'E' || fail "plant write"
import re, sys
s = open(sys.argv[1]).read().replace('.Rows111', '.RowsPlant')
s2 = re.sub(r'exact D4Packing\.CasePairs\.T2a\.Triples\.F27_20_le\.K\w+\.cell', 'sorry', s, count=1)
assert s2 != s; open(sys.argv[2], 'w').write(s2)
E
lake build $B.F27_20_le.RowsPlant >> $LOG 2>&1 || { rm -f $P; fail "plant build"; }
audit $B.F27_20_le.RowsPlant
cat scratch/AuditC2720.out >> $LOG
python3 -I -c "import re,sys; t=open('scratch/AuditC2720.out').read(); m=re.search(r\"RowsPlant\.row' depends on axioms: \[([^\]]*)\]\", t); sys.exit(0 if m and 'sorryAx' in m.group(1) else 1)" || { rm -f $P; fail "plant not red"; }
rm -f $P; find .lake/build -name 'RowsPlant*' -delete
sha256sum $BD/F27_20_*/Rows*.lean | tee -a $LOG
echo PASS | tee -a $LOG
