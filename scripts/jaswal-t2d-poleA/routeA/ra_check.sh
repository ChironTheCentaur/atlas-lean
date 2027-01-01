#!/bin/bash
# ra_check.sh TREE ROOT OUT CHAIN THM : route A, steps 2-6, after ra_stage.py has filled ROOT.
#
#   TREE  the atlas-lean worktree, Lake-built (the c2624pc tree at 6c831b3, Cert2624Final.lean copied to its module path)
#   ROOT  the staged degree-16 oleans (ra_stage.py: ROUTEA.SHA256SUMS, ROUTEA_STAGE.tsv)
#   OUT   a new directory: merged olean root OUT/lib, logs, ROUTEA_RESULT.md
#   CHAIN lines `<Module>` in compile order (mk_chain.sh: the 11 Join modules, then Cert2624Final); each source is
#         TREE/<Module as path>.lean
#   THM   the theorem whose axioms are printed (D4Packing.CasePairs.Cert2624Final.cert2624)
#
# Steps, each a line `STEP <n> PASS|FAIL|NOT CHECKED <detail>` in OUT/ROUTEA_RESULT.md:
#   1 tree: HEAD commit (must equal $REV when set), `git status --porcelain` recorded; engine: check_engine.py TREE must
#     print ENGINE_B_OK <h> and every staged batch's done.tsv engine must be <h> (ROUTEA_STAGE.tsv, set of values = {h})
#   2 toolchain: `lean --version` must equal $TC (the MANIFEST line ra_stage.py checked)
#   3 bytes: every file in ROOT/ROUTEA.SHA256SUMS re-hashed (sha256sum -c); the staged set must not meet Lake's own lib
#     (a module both staged and Lake-built would be ambiguous), and no chain module may have an olean in either
#   4 imports: ImportsOf.lean reads the header of every staged olean; every import outside the staged set and outside
#     the chain, plus every import of a chain source, must be Lake-built in TREE (`$BUILD` builds the missing atlas ones;
#     then each must have an olean: set of missing = empty)
#   5 compile: OUT/lib = symlinks to Lake's atlas lib + the staged files (Lean finds a module under the FIRST search-path
#     entry that has its top-level directory, so the two cannot be separate LEAN_PATH entries: tested in TESTS_A.md);
#     each chain module `lean -R TREE -o OUT/lib/<p>.olean -i ...`, rc 0 and no `error:` line
#   6 axioms: `#print axioms` of each THM (comma list) over OUT/lib: each printed set must equal $AXIOMS exactly (default propext,
#     Classical.choice, Quot.sound)
#   7 kernel: `leanchecker` on every chain module (re-checks their own declarations in the kernel; `--fresh` on the cells
#     is the kernel half of a rebuild, not done here: LC_EXTRA=<file of modules> adds modules, LC_FRESH=1 adds --fresh)
# Plants (PLANT=sorry|kernel, for ra_plants.sh): sorry = the last chain source with its $PLANT_SED applied (default: row
# r4 := sorry, pin lines dropped) must make step 6 FAIL; kernel = an extra module that adds `False` with the kernel
# check skipped (debug.skipKernelTC) must pass steps 5-6 and make step 7 FAIL (so step 6 alone is not a kernel check).
# Verdict line last: `ROUTEA PASS` only if steps 1-7 all PASS; `ROUTEA PARTIAL` if none FAILed but one is NOT CHECKED.
# Restart: everything is re-derived; OUT/lib is rebuilt from scratch (symlinks, seconds); compiled chain outputs are
# redone (14 modules). Nothing here takes over an hour except step 4's Lake build if the tree is not built yet.
set -u
TREE=$(realpath "$1"); ROOT=$(realpath "$2"); OUT=$3; CHAIN=$4; THM=$5
TC=${TC:-Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)}
AXIOMS=${AXIOMS:-Classical.choice,Quot.sound,propext}
ENGINE_CHECK=${ENGINE_CHECK:-/mnt/project-files/board-1215-sidework/JASWAL-FINISH/engine/check_engine.py}
HERE=$(cd "$(dirname "$0")" && pwd)
BUILD=${BUILD:-lake build}
mkdir -p "$OUT/logs"; OUT=$(realpath "$OUT"); R=$OUT/ROUTEA_RESULT.md; : > "$R"
fails=0; nc=0
step() { echo "STEP $1 $2 $3" | tee -a "$R"; case $2 in FAIL) fails=$((fails+1));; NOT*) nc=$((nc+1));; esac; }
echo "# Route A check $(date -u +%FT%TZ)" >> "$R"

# 1 tree + engine
head=$(git -C "$TREE" rev-parse HEAD 2>/dev/null || echo none)
git -C "$TREE" status --porcelain > "$OUT/logs/tree_status.txt" 2>&1
if [ -n "${REV:-}" ] && [ "$head" != "$REV" ]; then step 1 FAIL "tree HEAD $head != REV $REV"
elif [ "$ENGINE_CHECK" = none ]; then step 1 "NOT CHECKED" "engine (ENGINE_CHECK=none); tree HEAD $head"
else
  eo=$(python3 -I "$ENGINE_CHECK" "$TREE" 2>&1); eh=$(echo "$eo" | awk '$1=="ENGINE_B_OK"{print $2}')
  es=$(awk -F'\t' '!/^#/{print $5}' "$ROOT/ROUTEA_STAGE.tsv" | sort -u | tr '\n' ' ')
  if [ -n "$eh" ] && [ "$es" = "$eh " ]; then step 1 PASS "tree HEAD $head, engine $eh = every staged batch's engine"
  else step 1 FAIL "tree HEAD $head; check_engine: $eo; staged engines: $es"; fi
fi

# 2 toolchain
lv=$(lean --version 2>&1)
[ "$lv" = "$TC" ] && step 2 PASS "$lv" || step 2 FAIL "lean --version '$lv' != '$TC'"

# 3 staged bytes, overlap
(cd "$ROOT" && sha256sum -c --quiet ROUTEA.SHA256SUMS) > "$OUT/logs/sums.txt" 2>&1; src=$?
nst=$(wc -l < "$ROOT/ROUTEA.SHA256SUMS")
if [ -n "${LP_ALL:-}" ]; then LPA=$LP_ALL; else LPA=$(cd "$TREE" && lake env printenv LEAN_PATH); fi
AL=$(realpath -m "${ATLAS_LIB:-$TREE/.lake/build/lib/lean}")
OTHER=$(echo "$LPA" | tr ':' '\n' | while read -r p; do [ -n "$p" ] && [ "$(realpath -m "$p")" != "$AL" ] && echo "$p"; done | paste -sd:)
awk '{print $2}' "$ROOT/ROUTEA.SHA256SUMS" | sort > "$OUT/logs/staged.list"
(cd "$AL" && find . -type f | sed 's|^\./||' | sort) > "$OUT/logs/lake.list" 2>/dev/null
ov=$(comm -12 "$OUT/logs/staged.list" "$OUT/logs/lake.list" | wc -l)
mp() { echo "$1" | tr . /; }
stale=0; while read -r m; do [ -z "$m" ] && continue; p=$(mp "$m").olean
  { [ -e "$AL/$p" ] || [ -e "$ROOT/$p" ]; } && { echo "stale chain olean $p" >> "$OUT/logs/stale.txt"; stale=$((stale+1)); }; done < "$CHAIN"
if [ $src -eq 0 ] && [ "$ov" = 0 ] && [ $stale = 0 ]; then step 3 PASS "$nst staged files re-hashed; 0 also in Lake's lib; 0 stale chain oleans; sums $(sha256sum < "$ROOT/ROUTEA.SHA256SUMS" | cut -c1-16)"
else step 3 FAIL "sha256sum -c rc $src ($(grep -c FAILED "$OUT/logs/sums.txt") FAILED), overlap with Lake lib $ov, stale chain oleans $stale"; fi

# 4 imports outside the staged set
grep '\.olean$' "$OUT/logs/staged.list" | sed "s|^|$ROOT/|" > "$OUT/logs/staged_oleans.txt"
lean --run "$HERE/ImportsOf.lean" "$OUT/logs/staged_oleans.txt" "$OUT/logs/imports.tsv" > "$OUT/logs/imports.log" 2>&1; irc=$?
sed 's|\.olean$||; s|/|.|g' <(grep '\.olean$' "$OUT/logs/staged.list") | sort -u > "$OUT/logs/staged_mods.txt"
sort -u "$CHAIN" > "$OUT/logs/chain_mods.txt"
{ cut -f2 "$OUT/logs/imports.tsv"
  while read -r m; do [ -z "$m" ] && continue; sed -n 's/^\(public \)\?\(meta \)\?import \([A-Za-z0-9_.]*\).*/\3/p' "$TREE/$(mp "$m").lean"; done < "$CHAIN"
} | sort -u | comm -23 - "$OUT/logs/staged_mods.txt" | comm -23 - "$OUT/logs/chain_mods.txt" > "$OUT/logs/ext_imports.txt"
pkgs=$(cd "$AL" && ls -d */ 2>/dev/null | tr -d / | paste -sd'|')
grep -E "^(${pkgs:-NONE})(\.|$)" "$OUT/logs/ext_imports.txt" > "$OUT/logs/atlas_imports.txt"
missing() { while read -r m; do [ -e "$AL/$(mp "$m").olean" ] || echo "$m"; done < "$OUT/logs/atlas_imports.txt"; }
missing > "$OUT/logs/to_build.txt"
if [ -s "$OUT/logs/to_build.txt" ]; then (cd "$TREE" && $BUILD $(cat "$OUT/logs/to_build.txt")) > "$OUT/logs/lake_build.log" 2>&1; fi
missing > "$OUT/logs/still_missing.txt"
# other packages' imports (Mathlib, Init, ...) must resolve on the other entries
nother=0; while read -r m; do grep -qxF "$m" "$OUT/logs/atlas_imports.txt" && continue; f=$(mp "$m").olean; ok=0
  case $m in Init|Init.*|Lean|Lean.*|Std|Std.*|Lake|Lake.*) ok=1;; esac
  [ $ok = 0 ] && for p in $(echo "$OTHER" | tr ':' ' '); do [ -e "$p/$f" ] && { ok=1; break; }; done
  [ $ok = 0 ] && { echo "$m" >> "$OUT/logs/still_missing.txt"; nother=$((nother+1)); }; done < "$OUT/logs/ext_imports.txt"
if [ $irc -eq 0 ] && [ ! -s "$OUT/logs/still_missing.txt" ]; then step 4 PASS "$(tail -1 "$OUT/logs/imports.log"); $(wc -l < "$OUT/logs/ext_imports.txt") outside imports, $(wc -l < "$OUT/logs/to_build.txt") Lake-built now, 0 missing"
else step 4 FAIL "ImportsOf rc $irc; missing $(wc -l < "$OUT/logs/still_missing.txt") (logs/still_missing.txt)"; fi

# 5 merged root + compile
rm -rf "$OUT/lib"; mkdir -p "$OUT/lib"
cp -as "$AL/." "$OUT/lib/" 2> "$OUT/logs/merge.err"; m1=$?
(cd "$ROOT" && awk '{print $2}' ROUTEA.SHA256SUMS | while read -r f; do mkdir -p "$OUT/lib/$(dirname "$f")"; ln -s "$ROOT/$f" "$OUT/lib/$f" || echo "link $f"; done) >> "$OUT/logs/merge.err" 2>&1
m2=$(grep -c . "$OUT/logs/merge.err")
export LEAN_PATH=$OUT/lib${OTHER:+:$OTHER}
CH=$CHAIN
if [ "${PLANT:-}" = kernel ]; then
  mkdir -p "$OUT/plant/RouteAPlant"; cp "$HERE/plants/Kernel.lean" "$OUT/plant/RouteAPlant/Kernel.lean"
  { cat "$CHAIN"; echo RouteAPlant.Kernel; } > "$OUT/plant/chain"; CH=$OUT/plant/chain
fi
c5=0; : > "$OUT/logs/compile.tsv"
while read -r m; do [ -z "$m" ] && continue; p=$(mp "$m"); s=$TREE/$p.lean; rt=$TREE
  [ "$m" = RouteAPlant.Kernel ] && { s=$OUT/plant/$p.lean; rt=$OUT/plant; }
  if [ "${PLANT:-}" = sorry ] && [ "$m" = "$(tail -1 "$CHAIN")" ]; then
    mkdir -p "$OUT/plant/$(dirname "$p")"; sed -E "${PLANT_SED:-s/^(  r4 := ).*/\1sorry/; /^\/-- info: /d; /^#guard_msgs in\$/d; /^#print axioms cert2624\$/d}" "$s" > "$OUT/plant/$p.lean"
    cmp -s "$s" "$OUT/plant/$p.lean" && { echo "PLANT sorry: sed changed nothing"; c5=$((c5+1)); }
    s=$OUT/plant/$p.lean; rt=$OUT/plant; fi
  mkdir -p "$OUT/lib/$(dirname "$p")"
  t0=$(date +%s); lean -R "$rt" -o "$OUT/lib/$p.olean" -i "$OUT/lib/$p.ilean" "$s" > "$OUT/logs/c_$m.log" 2>&1; rc=$?; t1=$(date +%s)
  e=$(grep -c "error" "$OUT/logs/c_$m.log")
  printf '%s\t%s\t%s\t%s\t%s\n' "$m" "$rc" "$e" "$((t1-t0))" "$(sha256sum < "$s" | cut -c1-64)" >> "$OUT/logs/compile.tsv"
  { [ $rc -ne 0 ] || [ "$e" != 0 ]; } && c5=$((c5+1))
done < "$CH"
nch=$(grep -c . "$CH")
if [ $m1 -eq 0 ] && [ "$m2" = 0 ] && [ $c5 = 0 ]; then step 5 PASS "$nch modules compiled with lean -o over one merged root (logs/compile.tsv)"
else step 5 FAIL "merge rc $m1, merge errors $m2, failed modules $c5 (logs/compile.tsv)"; fi

# 6 axioms (THM may be a comma list: each printed theorem's set must equal $AXIOMS)
{ grep -v '^$' "$CHAIN" | sed 's/^/import /'; echo "$THM" | tr ',' '\n' | sed 's/^/#print axioms /'; } > "$OUT/Axioms.lean"
lean "$OUT/Axioms.lean" > "$OUT/logs/axioms.txt" 2>&1; arc=$?
want=$(echo "$AXIOMS" | tr ',' '\n' | sort | paste -sd,); a6=0; a6d=""
for t in $(echo "$THM" | tr ',' ' '); do
  got=$(tr '\n' ' ' < "$OUT/logs/axioms.txt" | sed -n "s/.*'$t' depends on axioms: \[\([^]]*\)\].*/\1/p" | tr -d ' ' | tr ',' '\n' | sort | paste -sd,)
  grep -q "'$t' does not depend on any axioms" "$OUT/logs/axioms.txt" && got=NONE
  [ "$got" = "$want" ] || { a6=$((a6+1)); a6d="$a6d $t={${got:-none printed}}"; }
done
if [ $arc -eq 0 ] && [ $a6 = 0 ]; then step 6 PASS "axioms of $(echo "$THM" | tr ',' ' ' | wc -w) theorems = {$want}"
else step 6 FAIL "lean rc $arc; $a6 theorems differ from {$want}:$a6d (logs/axioms.txt)"; fi

# 7 kernel re-check
LCM=$(grep -v '^$' "$CH"; [ -n "${LC_EXTRA:-}" ] && cat "$LC_EXTRA")
leanchecker ${LC_FRESH:+--fresh} $LCM > "$OUT/logs/leanchecker.txt" 2>&1; lrc=$?
if [ $lrc -eq 0 ] && ! grep -qi "problem\|exception\|error" "$OUT/logs/leanchecker.txt"; then step 7 PASS "leanchecker${LC_FRESH:+ --fresh} on $(echo "$LCM" | wc -l) modules"
else step 7 FAIL "leanchecker rc $lrc: $(grep -m1 -i 'problem\|exception\|error' "$OUT/logs/leanchecker.txt")"; fi

{ echo; echo "tree $head"; echo "ROUTEA.SHA256SUMS $(sha256sum < "$ROOT/ROUTEA.SHA256SUMS" | cut -c1-64)"
  echo "ROUTEA_STAGE.tsv $(sha256sum < "$ROOT/ROUTEA_STAGE.tsv" | cut -c1-64)"
  echo "outputs:"; while read -r m; do [ -z "$m" ] && continue; p=$(mp "$m"); echo "  $(sha256sum < "$OUT/lib/$p.olean" 2>/dev/null | cut -c1-64) $p.olean"; done < "$CH"
  echo "plant: ${PLANT:-none}"; } >> "$R"
if [ $fails -gt 0 ]; then v="ROUTEA FAIL ($fails steps)"; elif [ $nc -gt 0 ]; then v="ROUTEA PARTIAL ($nc steps not checked)"; else v="ROUTEA PASS"; fi
echo "$v" | tee -a "$R"
[ $fails = 0 ] && [ $nc = 0 ]
