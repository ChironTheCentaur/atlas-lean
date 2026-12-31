#!/usr/bin/env bash
# run_plants.sh SCRATCH: planted check of run_piece3.sh's olean block (source shipping, kit 6073ff7878f on).
# Cuts the block out of ../run_piece3.sh AS IT IS NOW (so the check is bound to these bytes: its sha256 is printed), runs it on a
# fake batch in a fresh git repo under SCRATCH (must not exist), in three cases, and compares SETS, not counts:
#   clean  : rc 0, shipped tar holds exactly the 6 .lean created (path set equal), SOURCES.sha256 lists the same 6
#   edit   : a line appended to one cell .lean right after SOURCES.sha256 is written  -> rc 8, nothing in OLEANS_DIR
#   miss   : one cell .lean deleted, its .olean kept                                  -> rc 8, nothing in OLEANS_DIR
# Needs lean on PATH (the block writes `lean --version` into MANIFEST). Exit 0 only if all three cases come out as required.
# Based on xusx's harness (g4/deg16-containers/xusx/check_sources_20261231/, which checked da096bd402d).
set -u; S=${1:?usage: run_plants.sh SCRATCH}; [ -e "$S" ] && { echo "SCRATCH $S exists: give a new path"; exit 2; }
HERE=$(cd "$(dirname "$0")" && pwd); P=$HERE/../run_piece3.sh; mkdir -p "$S"; S=$(cd "$S" && pwd)
awk '/if \[ "\$\{OLEANS:-1\}" != 0 \]/{f=1} f{print} f&&/rm -rf "\$X"; fi$/{exit}' "$P" > "$S/block.sh"
[ "$(grep -c 'oleans shipped' "$S/block.sh")" = 1 ] || { echo "harness: block not found in $P"; exit 99; }
awk '{print} /> "\$X\/s\/SOURCES.sha256"$/{print "    [ -n \"${PLANT:-}\" ] && echo \"-- planted line\" >> \"$PLANT\""; n++} END{exit n!=1}' "$S/block.sh" > "$S/block_hook.sh" ||
  { echo "harness: hook point not found exactly once"; exit 99; }
echo "run_piece3.sh sha256 $(sha256sum < "$P" | cut -c1-64)  block sha256 $(sha256sum < "$S/block.sh" | cut -c1-64)"
SL=SFAKE; PC=T000_b0_k000; DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL
MODS="Tab CellTab Cells/$PC Cells/${PC}_e1_c0 Cells/${PC}_e2_c0 Pieces/$PC"
mk() { T=$S/$1; mkdir -p "$T/tree" && cd "$T/tree" && git init -q . && git -c user.name=x -c user.email=x@x commit -q --allow-empty -m x || exit 99
  for m in $MODS; do mkdir -p "$(dirname "$DP/$m")" ".lake/build/lib/lean/$(dirname "$DP/$m")"; echo "-- src $m" > "$DP/$m.lean"; echo "olean $m" > ".lake/build/lib/lean/$DP/$m.olean"; done
  mkdir -p "$T/runs/${SL}_$PC" "$T/tmp"; echo d > "$T/runs/${SL}_$PC/done.tsv"; echo g > "$T/runs/${SL}_$PC/GATE.md"; }
go() { ( cd "$S/$1/tree" && SL=$SL PC=$PC DP=$DP RUNS=$S/$1/runs R=$S/$1/runs/${SL}_$PC REBUILD_OF= OLEANS_DIR=$S/$1/oleans OLEANS_TMP=$S/$1/tmp PLANT=${2:-} bash "$S/block_hook.sh" ) > "$S/$1.log" 2>&1; echo $?; }
ok=0
mk clean; rc=$(go clean); want=$(for m in $MODS; do echo "$DP/$m.lean"; done | sort)
got=$(cat "$S"/clean/oleans/${SL}_$PC.oleans.tgz.p[0-9][0-9] 2>/dev/null | tar tzf - 2>/dev/null | grep '\.lean$' | sort)
src=$(cat "$S"/clean/oleans/${SL}_$PC.oleans.tgz.p[0-9][0-9] 2>/dev/null | tar xzOf - SOURCES.sha256 2>/dev/null | cut -c67- | sort)
if [ "$rc" = 0 ] && [ "$got" = "$want" ] && [ "$src" = "$want" ]; then echo "clean: PASS (rc 0, 6 sources shipped, set equal)"; else echo "clean: FAIL (rc $rc)"; ok=1; fi
mk edit; rc=$(go edit "$S/edit/tree/$DP/Cells/${PC}_e1_c0.lean")
if [ "$rc" = 8 ] && [ ! -e "$S/edit/oleans" ] && grep -q 'olean tar failed' "$S/edit.log"; then echo "edit: PASS (rc 8, red as required)"; else echo "edit: FAIL (rc $rc)"; ok=1; fi
mk miss; rm -f -- "$S/miss/tree/$DP/Cells/${PC}_e2_c0.lean"; rc=$(go miss)
if [ "$rc" = 8 ] && [ ! -e "$S/miss/oleans" ] && grep -q 'has no .lean source' "$S/miss.log"; then echo "miss: PASS (rc 8, red as required)"; else echo "miss: FAIL (rc $rc)"; ok=1; fi
echo "logs: $S/{clean,edit,miss}.log"; exit $ok
