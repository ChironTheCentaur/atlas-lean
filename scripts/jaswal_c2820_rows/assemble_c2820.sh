#!/bin/bash
# c2820 final assembly: restore every 28-20 root(b) cut cell, build the 12 triple-row modules (files m6, m7, m8 x types
# 000 001 011 111), audit their axioms (with a red plant).
#
# usage: ATL=<atlas-lean checkout> LED=<ledger dir> BAT=<batch tar dir> bash assemble_c2820.sh
#   ATL: atlas-lean at claude/project-thread-837y4h (the cut tables, #1138) or a descendant, engine B, every cell's build
#        outputs in place (restore_2820.py --build, run beforehand, possibly sharded over helpers and shipped back).
#   LED: the ledger, one record per cell (BB7-rootb/c2820/ledger/*.jsonl, with the PC's cells added).
#   BAT: the batch tars the records name.  OUT (optional): packed cell outputs (restore_2820.py --pack) to extract first.
# Steps (each must pass, else FAIL):
#   0. census: the ledger's (file, type, cid) set equals the set of cells the 12 cut tables list (988), as sets.
#   1. restore_2820.py (no --build): every cell's sources sha-checked against its record and written, and its top
#      module up to date for lake build --no-build (no cell is rebuilt here).
#   2. gen_rows_2820.py --check-only per row: every cell module of the cut table has an .olean.
#   3. gen_rows_2820.py writes RootB/Cells/<file>/Rows<T>.lean; lake build the 12.
#   4. axiom audit (scratch/AuditC2820.lean, #print axioms of each `row`): every row's axioms within
#      {propext, Classical.choice, Quot.sound}, exactly 12 distinct rows reported, no `error` in the output.
#      The exit code of lean is NOT used.
#   5. plant: a copy of m8 Rows111 with its first cell proof replaced by `sorry` (module RowsPlant, deleted after) must
#      make the audit report sorryAx for it. A green audit counts only if the plant is red.
# Logs: $LOG (default ./assemble_c2820.log). Prints sha256 of the 12 Rows files, then PASS or FAIL <step> last.
set -u
ATL=${ATL:?}; LED=${LED:?}; BAT=${BAT:?}; LOG=${LOG:-$PWD/assemble_c2820.log}
G=$(cd "$(dirname "$0")" && pwd)
B=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.RootB.Cells
BD=$ATL/MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/RootB/Cells
NS=D4Packing.CasePairs.RootB.Cells
FILES="F28_20_m6 F28_20_m7 F28_20_m8"; TYPES="000 001 011 111"
export ATL
fail() { echo "FAIL $1" | tee -a $LOG; exit 1; }
: > $LOG
cd $ATL || fail cd
# 0
python3 -I - "$LED" "$BD" <<'E' >> $LOG 2>&1 || fail census
import glob, json, re, sys
led, bd = sys.argv[1], sys.argv[2]
need = set()
for D in ['F28_20_m6', 'F28_20_m7', 'F28_20_m8']:
    for T in ['000', '001', '011', '111']:
        s = open('%s/%s/Cut/L%s.lean' % (bd, D, T)).read()
        for f, j, b in re.findall(r'def cells_c(\w+?)_j(\w+) : List Cell := \[(.*?)\]', s, re.S):
            for k, _ in enumerate([x for x in b.split(',') if x.strip()]):
                need.add((D, T, 'T%s_%s_j%s_c%d' % (T, f, j, k)))
have = []
for fn in glob.glob(led + '/*.jsonl'):
    for line in open(fn):
        if line.strip():
            r = json.loads(line); have.append((r['file'], r['type'], r['cid']))
print('CENSUS table cells', len(need), 'ledger records', len(have), 'distinct', len(set(have)),
      'missing', sorted(need - set(have))[:20], 'extra', sorted(set(have) - need)[:20])
sys.exit(0 if len(have) == len(set(have)) and set(have) == need else 1)
E
# 1
python3 -I $G/restore_2820.py "$LED" "$BAT" ${OUT:+--out "$OUT"} >> $LOG 2>&1 || fail restore
# 2 + 3
MODS=""
for D in $FILES; do for T in $TYPES; do
  python3 -I $G/gen_rows_2820.py $D $T /tmp/rows2820_check.lean --check-only >> $LOG 2>&1 || fail "missing cells $D $T"
  python3 -I $G/gen_rows_2820.py $D $T $BD/$D/Rows$T.lean >> $LOG 2>&1 || fail "gen_rows $D $T"
  grep -q sorry $BD/$D/Rows$T.lean && fail "sorry in Rows$T of $D"
  MODS="$MODS $B.$D.Rows$T"
done; done
lake build $MODS >> $LOG 2>&1 || fail "build rows"
# 4
mkdir -p scratch
audit() {  # $1 = extra module (or empty); writes scratch/AuditC2820.out
  { for m in $MODS $1; do echo "import $m"; done
    for D in $FILES; do for T in $TYPES; do echo "#print axioms $NS.$D.Rows$T.row"; done; done
    [ -n "$1" ] && echo "#print axioms $NS.F28_20_m8.RowsPlant.row"; } > scratch/AuditC2820.lean
  lake env lean scratch/AuditC2820.lean > scratch/AuditC2820.out 2>&1
}
audit ""
cat scratch/AuditC2820.out >> $LOG
python3 -I - scratch/AuditC2820.out <<'E' || fail "axiom audit"
import re, sys
t = open(sys.argv[1]).read()
hits = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", t)
ok = {'propext', 'Classical.choice', 'Quot.sound'}
rows = [n for n, _ in hits if n.endswith('.row')]
bad = [(n, a) for n, a in hits if not set(x.strip() for x in a.split(',') if x.strip()) <= ok]
print('AUDIT rows', len(rows), 'bad', bad)
sys.exit(0 if len(rows) == 12 and len(set(rows)) == 12 and not bad and 'error' not in t else 1)
E
# 5
P=$BD/F28_20_m8/RowsPlant.lean
python3 -I - $BD/F28_20_m8/Rows111.lean $P <<'E' || fail "plant write"
import re, sys
s = open(sys.argv[1]).read().replace('.Rows111', '.RowsPlant')
s2 = re.sub(r'exact D4Packing\.CasePairs\.RootB\.Cells\.F28_20_m8\.K\w+\.cell S hh hn', 'sorry', s, count=1)
assert s2 != s; open(sys.argv[2], 'w').write(s2)
E
lake build $B.F28_20_m8.RowsPlant >> $LOG 2>&1 || { rm -f $P; fail "plant build"; }
audit $B.F28_20_m8.RowsPlant
cat scratch/AuditC2820.out >> $LOG
python3 -I -c "import re,sys; t=open('scratch/AuditC2820.out').read(); m=re.search(r\"RowsPlant\.row' depends on axioms: \[([^\]]*)\]\", t); sys.exit(0 if m and 'sorryAx' in m.group(1) else 1)" || { rm -f $P; fail "plant not red"; }
rm -f $P; find .lake/build -name 'RowsPlant*' -delete
sha256sum $BD/F28_20_m*/Rows*.lean | tee -a $LOG
echo PASS | tee -a $LOG
