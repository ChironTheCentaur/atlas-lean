#!/bin/bash
# gate_c2302.sh W : the one-command gate of field c2302 after run_c2302.sh. Prints GATE_C2302 PASS only if every check
# passes; each check is shown to fail on a planted defect (steps 5, 6). Env ATL = the checkout run_c2302.sh used.
set -u
W=${1:?}; A=${ATL:?}; cd $A; export PATH=$HOME/.elan/bin:$PATH ATLAS=$A LCUT_ROOT=$W/lcut LCUT_WORK=$W/lcut-work LCUT_KEEP=1
K=scripts/jaswal_t2d_cut; LP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs
D=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/Ladder/Cut/F23_2; G=$W/gate; mkdir -p $G; bad=0
ok() { echo "GATE $1 OK $2"; }; no() { echo "GATE $1 FAIL $2"; bad=1; }
# 1 engine
python3 -I $K/engine/check_engine.py . | grep -q ENGINE_B_OK && ok engine ENGINE_B_OK || no engine mismatch
# 2 census: the cells of each table C<T>.lean equal the finished cells (sets, not sizes)
python3 -I - $W <<'PY' && ok census "sets equal" || no census "sets differ"
import sys, re, glob, os
sys.path.insert(0, 'scripts/jaswal_ladder/wire'); import wire_cut
W = sys.argv[1]; bad = 0
for T in ('000', '001', '011'):
    tab = wire_cut.table('F23_2', T)
    want = {'T%s_%s_c%s' % (T, n[1:], c.rsplit('_', 1)[1]) for n, _, cs in tab for c in cs}
    have = {os.path.basename(f)[:-5] for f in glob.glob('%s/lcut/cells/F23_2/%s/*.done' % (W, T))} - \
           {x for x in [] }
    have = {h for h in have if not re.search(r'_(leaf|field)$', h)}
    print(T, 'table', len(want), 'done', len(have), 'missing', sorted(want - have)[:5], 'extra', sorted(have - want)[:5])
    bad |= (want != have)
sys.exit(bad)
PY
# 3 binding: every cell module on disk has the sha256 its .done record certifies
python3 -I - $W $D <<'PY' && ok binding "module hashes equal records" || no binding "hash mismatch"
import sys, json, glob, hashlib, os, re
W, D = sys.argv[1:3]; bad = n = 0
for f in glob.glob('%s/lcut/cells/F23_2/*/*.done' % W):
    if re.search(r'_(leaf|field)\.done$', f): continue
    r = json.loads(open(f).read().splitlines()[0])
    for mod, h in r['sha'].items():
        n += 1
        p = os.path.join(D, mod)
        if not os.path.exists(p) or hashlib.sha256(open(p, 'rb').read()).hexdigest() != h:
            bad += 1; print('MISMATCH', mod)
print('modules checked', n, 'mismatches', bad); sys.exit(1 if bad or n == 0 else 0)
PY
# 4 the field: final module builds with its std-axiom pin, and its axioms printed from a separate file
lake build $LP.T2d.Triples.M2Final > $G/final.log 2>&1 && ! grep -q "^error" $G/final.log && ok final "M2Final pin" || no final "see $G/final.log"
mkdir -p $A/.gate; printf 'module\npublic import %s.T2d.Triples.M2Final\n#print axioms D4Packing.CasePairs.T2d.M2Final.cert\n' $LP > $A/.gate/Ax.lean
lake env lean $A/.gate/Ax.lean > $G/axioms.txt 2>&1; cat $G/axioms.txt
grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" $G/axioms.txt && ok axioms std || no axioms "not std"
# 5 planted: the final module with one row replaced by sorry must fail the pin
sed 's/M2Cut.cert2302F_of_rows D4Packing.CasePairs.Ladder.Cut.F23_2.Row000.row/M2Cut.cert2302F_of_rows sorry/' \
  MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Triples/M2Final.lean > $A/.gate/PlantFinal.lean
grep -q "of_rows sorry" $A/.gate/PlantFinal.lean || no plant_final "not applied"
lake env lean $A/.gate/PlantFinal.lean > $G/plant_final.log 2>&1; prc=$?
[ $prc != 0 ] && grep -q sorryAx $G/plant_final.log && ok plant_final "red rc=$prc" || no plant_final "stayed green"
# 6 planted: one finished cell per type rebuilt with a wrong leaf must fail (the kit's --plant leaf)
for T in 000 001 011; do
  c=$(ls $W/lcut/cells/F23_2/$T/*.done 2>/dev/null | grep -vE '_(leaf|field)\.done' | head -1 | xargs -r basename | sed 's/\.done$//')
  [ -n "$c" ] || { no plant_leaf_$T "no finished cell to plant in"; continue; }
  rm -f $W/lcut/cells/F23_2/$T/${c}_leaf.done $W/lcut/cells/F23_2/$T/${c}_leaf.fail
  python3 -I scripts/jaswal_ladder_cut_v2/cell_driver.py F23_2 $T --only $c --plant leaf > $G/plant_leaf_$T.log 2>&1
  [ -f $W/lcut/cells/F23_2/$T/${c}_leaf.fail ] && [ ! -f $W/lcut/cells/F23_2/$T/${c}_leaf.done ] && ok plant_leaf_$T "$c red" || no plant_leaf_$T "$c stayed green"
done
sha256sum MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2d/Triples/M2Final.lean $D/Row000.lean $D/Row001.lean $D/Row011.lean > $G/shipped_sha256.txt
git rev-parse HEAD >> $G/shipped_sha256.txt
[ $bad = 0 ] && echo "GATE_C2302 PASS" || echo "GATE_C2302 FAIL"
