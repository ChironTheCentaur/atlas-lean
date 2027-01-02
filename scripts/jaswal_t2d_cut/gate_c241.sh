#!/bin/bash
# gate_c241.sh W : the one-command gate of field c241 after run_c241.sh. Prints GATE_C241 PASS only if every check
# passes; steps 5 and 6 plant the defect each check exists to catch. Env ATL = the checkout run_c241.sh used.
set -u
W=${1:?}; A=${ATL:?}; cd $A; export PATH=$HOME/.elan/bin:$PATH ATLAS=$A LCUT_ROOT=$W/lcut LCUT_WORK=$W/lcut-work LCUT_KEEP=1
K=scripts/jaswal_t2d_cut; LP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
M=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs; G=$W/gate; mkdir -p $G; bad=0
ok() { echo "GATE $1 OK $2"; }; no() { echo "GATE $1 FAIL $2"; bad=1; }
SL=$(sed -n '/def Triples241 : Prop :=/,/^$/p' $M/T2d/Certs.lean | grep -o 'FP2_[0-9_]*\.TriplesOK' | sed 's/^FP2_//;s/\.TriplesOK$//')
[ $(echo $SL | wc -w) = 24 ] && ok slices 24 || no slices "not 24"
# 1 engine
python3 -I $K/engine/check_engine.py . | grep -q ENGINE_B_OK && ok engine ENGINE_B_OK || no engine mismatch
# 1b generated sources are the pinned bytes
(cd $M/Ladder && sha256sum -c --quiet $A/$K/c241/GENERATED_SHA256.txt) && ok generated "120 sha256 equal" || no generated differ
# 2 census: for every (slice, type) the cells of table C<T>.lean equal the finished cells (sets, not sizes)
python3 -I - $W $SL <<'PY' && ok census "sets equal (48 pairs)" || no census "sets differ"
import sys, re, glob, os
sys.path.insert(0, 'scripts/jaswal_ladder/wire'); import wire_cut
W, SL = sys.argv[1], sys.argv[2:]; bad = 0; tot = 0
for s in SL:
    for T in ('000', '001'):
        F = 'P2_' + s; tab = wire_cut.table(F, T)
        want = {'T%s_%s_c%s' % (T, n[1:], c.rsplit('_', 1)[1]) for n, _, cs in tab for c in cs}
        have = {os.path.basename(f)[:-5] for f in glob.glob('%s/lcut/cells/%s/%s/*.done' % (W, F, T))}
        have = {h for h in have if not re.search(r'_(leaf|field)$', h)}
        tot += len(want)
        if want != have:
            bad = 1; print(F, T, 'table', len(want), 'done', len(have), 'missing', sorted(want - have)[:5], 'extra', sorted(have - want)[:5])
print('cells in tables', tot); sys.exit(bad or tot == 0)
PY
# 3 binding: every cell module on disk has the sha256 its .done record certifies
python3 -I - $W $M/Ladder/Cut <<'PY' && ok binding "module hashes equal records" || no binding "hash mismatch"
import sys, json, glob, hashlib, os, re
W, D = sys.argv[1:3]; bad = n = 0
for f in glob.glob('%s/lcut/cells/P2_*/*/*.done' % W):
    if re.search(r'_(leaf|field)\.done$', f): continue
    F = f.split('/')[-3]
    r = json.loads(open(f).read().splitlines()[0])
    for mod, h in r['sha'].items():
        n += 1; p = os.path.join(D, F, mod)
        if not os.path.exists(p) or hashlib.sha256(open(p, 'rb').read()).hexdigest() != h:
            bad += 1; print('MISMATCH', F, mod)
print('modules checked', n, 'mismatches', bad); sys.exit(1 if bad or n == 0 else 0)
PY
# 4 the field: final module builds with its std-axiom pin; axioms printed again from a separate file
lake build $LP.T2d.Triples.C241Final > $G/final.log 2>&1 && ! grep -q "^error" $G/final.log && ok final "C241Final pin" || no final "see $G/final.log"
mkdir -p $A/.gate; printf 'module\npublic import %s.T2d.Triples.C241Final\n#print axioms D4Packing.CasePairs.T2d.C241Final.cert\n' $LP > $A/.gate/Ax241.lean
lake env lean $A/.gate/Ax241.lean > $G/axioms.txt 2>&1; cat $G/axioms.txt
grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" $G/axioms.txt && ok axioms std || no axioms "not std"
# 5 planted: the final module with its first row replaced by sorry must fail the pin
F0=$(echo $SL | cut -d' ' -f1)
sed "s/cert241F_of_rows D4Packing.CasePairs.Ladder.Cut.P2_$F0.Row000.row/cert241F_of_rows sorry/" $M/T2d/Triples/C241Final.lean > $A/.gate/PlantFinal241.lean
grep -q "of_rows sorry" $A/.gate/PlantFinal241.lean || no plant_final "not applied"
lake env lean $A/.gate/PlantFinal241.lean > $G/plant_final.log 2>&1; prc=$?
[ $prc != 0 ] && grep -q sorryAx $G/plant_final.log && ok plant_final "red rc=$prc" || no plant_final "stayed green"
# 6 planted: a finished cell rebuilt with a wrong leaf must fail, for both types (plain 000, pole 001) on two slices
for s in $F0 $(echo $SL | cut -d' ' -f24); do for T in 000 001; do
  F=P2_$s; c=$(ls $W/lcut/cells/$F/$T/*.done 2>/dev/null | grep -vE '_(leaf|field)\.done' | head -1 | xargs -r basename | sed 's/\.done$//')
  [ -n "$c" ] || { no plant_leaf_${s}_$T "no finished cell to plant in"; continue; }
  rm -f $W/lcut/cells/$F/$T/${c}_leaf.done $W/lcut/cells/$F/$T/${c}_leaf.fail
  python3 -I scripts/jaswal_ladder_cut_v2/cell_driver.py $F $T --only $c --plant leaf > $G/plant_leaf_${s}_$T.log 2>&1
  [ -f $W/lcut/cells/$F/$T/${c}_leaf.fail ] && [ ! -f $W/lcut/cells/$F/$T/${c}_leaf.done ] && ok plant_leaf_${s}_$T "$c red" || no plant_leaf_${s}_$T "$c stayed green"
done; done
sha256sum $M/T2d/Triples/C241Final.lean $M/Ladder/Cut/P2_*/Row00?.lean > $G/shipped_sha256.txt
git rev-parse HEAD >> $G/shipped_sha256.txt
[ $bad = 0 ] && echo "GATE_C241 PASS" || echo "GATE_C241 FAIL"
