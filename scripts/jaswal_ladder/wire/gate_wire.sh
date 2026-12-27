#!/bin/bash
# Gate for the finished ladder files: Wired/*.lean and CapstoneWired.lean (tracked in scripts/jaswal_ladder/wire/lean).
# Usage (atlas-lean root, elan on PATH): gate_wire.sh OUT ARCHDIR     (ARCHDIR/<F>/<archive> = the chart archives of
# finished.txt; build the charts first, one or two modules at a time: the build step here only finds them done)
#   0. a cold checkout first needs: wire.py unpack F ARCHIVE per archive, then wire.py gen (both write git-ignored files)
#   1. regenerate: wire.py reproduces the committed modules (scripts/jaswal_ladder/wire/lean) and the built ones byte for byte
#   2. every chart source in the tree is the one of its archive (sha256 pinned), and none is left over; no sorry,
#      axiom or native_decide in them
#   3. build Ladder.CapstoneWired; #print axioms of every exported theorem shows the standard axioms only
#   4. plants, each must fail for its reason
# Prints GATE PASS only if every step passed.
set -u
OUT=$1; ARCH=$2
exec > >(tee "$OUT") 2>&1
PKG=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder; DIR=${PKG//.//}
W=scripts/jaswal_ladder/wire; T=$(mktemp -d); fail=0
FIN=$(python3 -I -c "print(*eval(open('$W/finished.txt').read()))")
CUT=$(python3 -I -c "print(*[f for f, (k, _) in eval(open('$W/finished.txt').read()).items() if k == 'cut'])")
echo "head $(git rev-parse HEAD)  dirty $(git status --porcelain | wc -l)  date $(date -u +%FT%TZ)  finished: $FIN"
# Importing all chart modules at once passes Linux's default of 65530 mappings per process; lean then only says "failed to
# read file ...olean".
[ "$(cat /proc/sys/vm/max_map_count)" -ge 262144 ] || { echo "MAP_LIMIT_LOW: sysctl -w vm.max_map_count=1048576"; echo "GATE FAIL"; exit 1; }
echo "== 1. regenerate"
python3 -I $W/wire.py check && echo "REGEN_OK" || { echo REGEN_DIFF; fail=1; }
for f in $FIN; do sha256sum $DIR/Wired/$f.lean; done; sha256sum $DIR/CapstoneWired.lean
echo "== 2. chart sources"
python3 -I - $W/finished.txt $ARCH $DIR <<'EOF' || fail=1
import hashlib, os, re, sys, tarfile
fin, arch, d = eval(open(sys.argv[1]).read()), sys.argv[2], sys.argv[3]
bad = 0
for f, (kind, archs) in fin.items():
    src, fd = {}, '%s/%s' % (d, 'Cut/' + f if kind == 'cut' else f)
    for a, want in archs.items():
        p = '%s/%s/%s' % (arch, f, a)
        if hashlib.sha256(open(p, 'rb').read()).hexdigest() != want:
            print('ARCHIVE_SHA_BAD', p); bad = 1; continue
        with tarfile.open(p) as t:
            for m in t.getmembers():
                if m.isfile() and m.name.endswith('.lean'):
                    src[m.name] = t.extractfile(m).read()
    names = os.listdir(fd)
    if kind == 'cut':  # the other modules there are tracked in git
        names = [n for n in names if re.fullmatch(r'(K\d\w+|Row\d+|Tri)\.lean', n)]
    tree = {fd + '/' + n: open(fd + '/' + n, 'rb').read() for n in names}
    if set(src) != set(tree):
        print('SET_DIFF', f, sorted(set(src) ^ set(tree))[:5]); bad = 1
    diff = [n for n in src if tree.get(n) != src[n]]
    words = [n for n in src if re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b', src[n])]
    if diff or words:
        print('SOURCE_BAD', f, diff[:5], words[:5]); bad = 1
    print('SOURCES %s: %d modules, digest %s' % (f, len(src), hashlib.sha256(b''.join(
        n.encode() + b'\0' + hashlib.sha256(src[n]).digest() for n in sorted(src))).hexdigest()))
sys.exit(bad)
EOF
echo "== 3. build + axioms"
lake build $PKG.CapstoneWired > $T/build.log 2>&1; rc=$?; echo "BUILD_RC=$rc"; [ $rc -eq 0 ] || { grep -m5 error $T/build.log; fail=1; }
NS=D4Packing.CasePairs.Ladder; AX=$T/ax.lean
# with no file left open the capstone has no ladder input at all, and its theorems have other names
if grep -q '^structure OpenInputs' $DIR/CapstoneWired.lean; then TOP='OpenInputs.ladder thm_cases_of_open_triples'; else TOP='ladderInputs thm_cases_of_ladder'; fi
# Each audit file is itself a `module`, so lean reads only the exported part of each import. Every module stores the axioms of
# its exported theorems when it is built, and `#print axioms` looks them up there. A plain `import` also loads all proof
# terms, which does not fit 16 GB for the whole ladder. One audit per file, then one for the capstone; the sorry plant
# below is audited the same way.
: > $T/ax.out; : > $AX
audit() { # MODULE NAME...
  local m=$1 t; shift; { printf 'module\npublic import %s\n' $PKG.$m; for t in "$@"; do echo "#print axioms $NS.$t"; done; } > $T/a.lean; cat $T/a.lean >> $AX
  lake env lean $T/a.lean 2>&1 | python3 -I -c 'import re, sys; print(re.sub(r"\n\s+", " ", sys.stdin.read()), end="")' | tee -a $T/ax.out; }
for f in $FIN; do c=; case " $CUT " in *" $f "*) c=Cut.;; esac; audit $c$f.Tri $c$f.Tri.triples; done
audit CapstoneWired $(for f in $FIN; do echo Wired.t${f#F}; done; for t in $TOP; do echo Capstone.$t; done)
want=$(grep -c '^#print' $AX); STD='(propext|Classical\.choice|Quot\.sound)'
nstd=$(grep -cE "depends on axioms: \[$STD(, $STD)*\]$" $T/ax.out); echo "AXIOMS std=$nstd, want $want"; [ "$nstd" -eq "$want" ] || fail=1
echo "== 4. plants"
PD=$DIR/Wired/Plant; mkdir -p $PD
plant() { # NAME SOURCE OLD NEW : planted copy, own namespace (OLD = NEW = '' gives the unchanged control)
  python3 -I - "$DIR/$2.lean" "$PD/$1.lean" "$3" "$4" "$1" <<'EOF' || { echo "PLANT_BROKEN $1"; fail=1; }
import re, sys
s = open(sys.argv[1]).read(); old, new, name = sys.argv[3:6]
if old:
    assert old in s, old
    s = s.replace(old, new, 1)
ns = re.search(r'^namespace (\S+)$', s, re.M).group(1)
s = s.replace('namespace %s\n' % ns, 'namespace %s.Plant%s\n' % (ns, name)).replace('end %s\n' % ns, 'end %s.Plant%s\n' % (ns, name))
open(sys.argv[2], 'w').write(s)
EOF
  lake build $PKG.Wired.Plant.$1 > $T/$1.log 2>&1; }
red() { plant "$@"; local rc=$?; if [ $rc -ne 0 ] && grep -q "^error: MathlibExt.*Plant/$1.lean" $T/$1.log; then echo "PLANT_RED $1 ($(grep -m1 "^error: MathlibExt" $T/$1.log | sed 's|.*/||' | cut -c1-120))"; else echo "PLANT_GREEN $1 rc=$rc"; fail=1; fi; }
green() { if plant "$1" "$2" '' ''; then echo "CONTROL_GREEN $1"; else echo "CONTROL_RED $1"; fail=1; fi; }
F1=; for f in $FIN; do case " $CUT " in *" $f "*) ;; *) F1=$f; break;; esac; done; C=$F1/T111_c62
green chartok $C
# one line of a chart's Bernstein table zeroed (a change in a last digit is within the rounding slack, so not a defect)
L=$(grep -m2 '^    0x' $DIR/$C.lean | tail -1)
red coeff $C "$L" "    0x$(printf '0%.0s' $(seq $((${#L} - 7)))),"
# the charts of one file offered for the next one
O=$(grep -m1 -o 'F2[0-9]_[0-9]\.Cert\.Triples' <(sed -n '/^structure OpenInputs/,/^$/p' $DIR/CapstoneWired.lean))
O=${O%%.*}; V=H
# no file open: the second finished box file takes the place of the open one
[ -n "$O" ] || { V=Wired; for f in $FIN; do case " $CUT $F1 " in *" $f "*) ;; *) O=$f; break;; esac; done; }
red file CapstoneWired "  t${O#F} := $V.t${O#F}" "  t${O#F} := Wired.t${F1#F}"
red swap CapstoneWired "  t${F1#F} := Wired.t${F1#F}" "  t${F1#F} := $V.t${O#F}"
red missing CapstoneWired "  t${F1#F} := Wired.t${F1#F}
" ""
red bound Wired/$F1 "$F1.Cert.Triples := by" "LBase.Triples $F1.tab $F1.ubar ($F1.upT.map (· - 1)) $F1.Tab.bQ $F1.Tab.wQ := by"
plant sorry Wired/$F1 "  unfold $F1.Tri.L
  rfl" "  sorry"; rc=$?
printf 'module\npublic import %s.Wired.Plant.sorry\n#print axioms %s.Wired.Plantsorry.t%s\n' $PKG $NS ${F1#F} > $T/s.lean
if [ $rc -eq 0 ] && lake env lean $T/s.lean 2>&1 | grep -q sorryAx; then echo "PLANT_RED sorry (builds, sorryAx caught)"; else echo "PLANT_GREEN sorry rc=$rc"; fail=1; fi
# a cut file's row with one cell offered for its neighbour (a row left out is a missing import, so it is not tested)
for f in $CUT; do
  R=Cut/$f/Row111; mapfile -t K < <(grep -oE 'K111_\w+\.cell' $DIR/$R.lean | awk '!s[$0]++' | head -2)
  green ${f}rowok $R; red ${f}cell $R "${K[0]}" "${K[1]}"
done
# an archive with one byte changed is refused
A=$(python3 -I -c "print(next(iter(eval(open('$W/finished.txt').read())['$F1'][1])))"); cp $ARCH/$F1/$A $T/$A; printf 'x' >> $T/$A
if python3 -I $W/wire.py unpack $F1 $T/$A > $T/un.log 2>&1; then echo "PLANT_GREEN archive"; fail=1; else grep -q "^sha256 of" $T/un.log && echo "PLANT_RED archive" || { echo "PLANT_BROKEN archive"; fail=1; }; fi
rm -rf $PD .lake/build/lib/lean/$DIR/Wired/Plant .lake/build/ir/$DIR/Wired/Plant
if [ $fail -eq 0 ]; then echo "GATE PASS"; else echo "GATE FAIL"; fi
