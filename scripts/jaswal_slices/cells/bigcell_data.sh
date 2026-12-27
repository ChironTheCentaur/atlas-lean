#!/usr/bin/env bash
# Data-only pack of the big cells (g4/bigcell/BIGCELL.tsv) for a machine with more memory: everything as generated
# Lean files at their tree paths, no scripts to run. For each listed cell:
#   tree/<DP>/Cells/<piece>_<cell>.lean    the cell module, generated exactly as build_cells.sh would (same tier ladder:
#                                          tier 1 eval, tier 2 eval, tier 3 stored corner rule; then k16.sh)
#   tree/<DP>/Cells/<piece>.lean           the piece's cell table (gen_cells.py from the deposit, as run_piece2.sh)
#   tree/<DP>/{Tab,CellTab}.lean           the slice modules (RUNS/slices/<S>/, as prep_slice.sh saved them)
# plus planted/<piece>_<cell>.lean (one cell with one leaf changed: must be refused), CELLS.tsv (cell, slice, piece,
# estimate, tier, form, sha256 of the module, atlas commit) and SHA256SUMS over every file (read back).
# Since 12-25 (split by check, build_cells.sh splitbuild): a listed cell whose largest piece net has at most SPLIT_MAXF
# fields (12,000) fits a 15 GB container (with swap) once split. It is not packed: it goes
# to CLOUD_LIST (g4/bigcell/CLOUD.tsv: slice, piece, cell, largest piece fields), for bigcell_cloud.sh. The pack's
# BIGCELL.tsv is the list less those cells.
# usage: bigcell_data.sh OUTDIR [PLANT_CELL]     (OUTDIR = jaswal-sp4-data checkout's folder for the pack)
set -u
O=$1; ROOT=$(cd "$(dirname "$0")/../../.." && pwd); cd "$ROOT"
G4=/mnt/project-files/board-1215-sidework/BB7-T2f/g4; RUNS=${RUNS:-$G4/g4b_runsB}
BL=${BIGCELL_LIST:-$G4/bigcell/BIGCELL.tsv}; DEP=${DEP:-/tmp/dep/sphere-packing-dimension-4-data}
AC=$(git rev-parse HEAD); [ -z "$(git status --porcelain --untracked-files=no scripts/jaswal_slices)" ] || { echo "scripts not committed"; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; mkdir -p "$T/tree" "$T/planted" "$T/gen"
printf 'cell\tslice\tpiece\test_MB\ttier\tform\tsha256\tatlas_commit\tmodule\n' > "$T/CELLS.tsv"
# the list grows while this runs (helpers append): every step reads one snapshot of it
S=$(mktemp); cp "$BL" "$S"; BL=$S; trap 'rm -rf "$T" "$S"' EXIT
PL=${2:-}; CL=${CLOUD_LIST:-$G4/bigcell/CLOUD.tsv}; CL2=${CLOUD_LIST2:-$G4/bigcell/CLOUD2.tsv}
# CLOUD3.tsv (12-26 23:20Z): largest piece net over CLOUD_MAXF and at most CLOUD3_MAXF fields (the T000 pieces, 19,652
# fields), for runners with at least BIGSWAP_GIB swap, which only bigcell_cloud.sh from this commit on reads
CL3=${CLOUD_LIST3:-$G4/bigcell/CLOUD3.tsv}
# CLOUD4.tsv (12-27): cells for runners on the chunked kit (build_cells.sh CHUNK_MAXF): largest piece over CLOUD3_MAXF and
# at most CLOUD4_MAXF fields (the 39,304-field pieces), or killed for memory on a runner from before chunking
# (cloud-results/<K>.fail-prechunk, renamed from .fail): a chunked piece peaks at about 12 GB
CL4=${CLOUD_LIST4:-$G4/bigcell/CLOUD4.tsv}
for x in "$CL" "$CL2" "$CL3" "$CL4"; do [ -s "$x" ] || printf 'slice\tpiece\tcell\tmax_piece_fields\n' > "$x"; done
# cloud: a cell that fits once split (see above); the cell's row goes to CLOUD_LIST once (flock)
cloud() { local mf; mf=$(python3 -I scripts/jaswal_slices/cells/split_cell.py "$1" x --fields) || { echo "split_cell --fields failed on $1"; exit 1; }
  # the planted cell stays in the pack (the PC's refusal check)
  [ "$SL $PC $C" = "${PL:-none}" ] && return 1
  # built already (a cloud runner's .done, or a PC result taken in by pcsync): not packed; its row stays in or joins a
  # cloud list, where runners skip it
  if [ -f "${CLOUD_OUT:-$G4/bigcell/cloud-results}/${SL}_${PC}_$C.done" ]; then
    ( flock 8; grep -q "^$SL	$PC	$C	" "$CL" "$CL2" "$CL3" "$CL4" || printf '%s\t%s\t%s\t%s\n' "$SL" "$PC" "$C" "$mf" >> "$CL2" ) 8> "$CL.lock"; return 0; fi
  # a cloud runner's part killed for memory (cloud-results/<K>.fail, oom=split): the cell goes to the PC, its row off
  # every cloud list, CLOUD4 included (12-27: S2310 T000_b0_k111 e183_c3, plain-form 27,000-field piece, killed at 29.3 GB
  # RAM + swap on the chunked kit; a kill on a kit from before chunking is renamed .fail-prechunk by hand instead)
  # CLOUD_LIST (12-26: S2385 T001_b1_k110 e181_c0, piece part about 19 GB, while e181_c1 of the same piece passed)
  if grep -qs "oom=split" "${CLOUD_OUT:-$G4/bigcell/cloud-results}/${SL}_${PC}_$C.fail"; then
    ( flock 8; for x in "$CL" "$CL2" "$CL3" "$CL4"; do awk -F'\t' -v s="$SL" -v p="$PC" -v c="$C" '!($1==s && $2==p && $3==c)' "$x" > "$x.new" && mv "$x.new" "$x"; done ) 8> "$CL.lock"; return 1; fi
  if [ -f "${CLOUD_OUT:-$G4/bigcell/cloud-results}/${SL}_${PC}_$C.fail-prechunk" ] ||
     { [ "$mf" -gt "${CLOUD3_MAXF:-20000}" ] && [ "$mf" -le "${CLOUD4_MAXF:-40000}" ]; }; then
    ( flock 8; for x in "$CL" "$CL2" "$CL3"; do awk -F'\t' -v s="$SL" -v p="$PC" -v c="$C" '!($1==s && $2==p && $3==c)' "$x" > "$x.new" && mv "$x.new" "$x"; done
      grep -q "^$SL	$PC	$C	" "$CL4" || printf '%s\t%s\t%s\t%s\n' "$SL" "$PC" "$C" "$mf" >> "$CL4" ) 8> "$CL.lock"; return 0; fi
  # a cell killed as split parts counts too (12-26: those kills were in containers without swap; bigcell_cloud.sh
  # requires 4 GiB swap, and a cell that still does not fit there ends in .fail and goes back to the PC by hand)
  # 12-26 08:50Z: largest piece nets of 15,300 and 17,576 fields also fit a container once split (S2385 T001_b0_k110
  # e211_c0 and S2420 T001_b1_k011 e191_c0 PASS in engB, parts at most 13.1 GB + 2.1 GB swap): those cells go to
  # CLOUD_LIST2 (CLOUD2.tsv), which only runners from this commit on read (older ones would defer them untried)
  local to=$CL; [ "$mf" -le "${SPLIT_MAXF:-12000}" ] || to=$CL2; [ "$mf" -le "${CLOUD_MAXF:-17576}" ] || to=$CL3
  [ "$mf" -le "${CLOUD3_MAXF:-20000}" ] || return 1
  ( flock 8; grep -q "^$SL	$PC	$C	" "$CL" "$CL2" "$CL3" "$CL4" || printf '%s\t%s\t%s\t%s\n' "$SL" "$PC" "$C" "$mf" >> "$to" ) 8> "$CL.lock"; return 0; }
awk -F'\t' 'NR>1 && $3!=""{print $1, $2, $3, $6, $8, $5}' "$BL" | sort -u | while read -r SL PC C ES DU OO; do
  ES=${ES%%,*}   # est=N[,maxf=M]
  DP=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL; MP=MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.$SL
  NS=D4Packing.CasePairs.T2f.$SL; TY=$(echo "${PC%%_*}" | tr T t); BR=${PC#*_b}; BR=${BR%%_*}; CO=${PC##*_k}
  # PREV (an earlier pack): a cell already in it, its module present with the sha256 its CELLS.tsv row names, is reused
  # as is (row and module; the planted copy too when it is the planted cell), so its dump extract is not needed again
  pr=$(awk -F'\t' -v c="$C" -v s="$SL" -v p="$PC" 'NR>1 && $1==c && $2==s && $3==p' "${PREV:-/nonexistent}/CELLS.tsv" 2>/dev/null)
  pf=${PREV:-/nonexistent}/tree/$DP/Cells/${PC}_$C.lean
  if [ -n "$pr" ] && [ -f "$pf" ] && [ "$(sha256sum "$pf" | cut -c1-64)" = "$(echo "$pr" | cut -f7)" ]; then
    cloud "$pf" && continue
    mkdir -p "$T/tree/$DP/Cells"; cp "$pf" "$T/tree/$DP/Cells/"; echo "$pr" >> "$T/CELLS.tsv"
    if [ ! -f "$T/tree/$DP/Tab.lean" ]; then for m in Tab CellTab; do cp "$RUNS/slices/$SL/$m.lean" "$T/tree/$DP/" || exit 1; done; fi
    [ -f "$T/tree/$DP/Cells/$PC.lean" ] || cp "$PREV/tree/$DP/Cells/$PC.lean" "$T/tree/$DP/Cells/" || exit 1
    if [ "$SL $PC $C" = "${PL:-none}" ]; then pp=$PREV/planted/$DP/Cells/${PC}_$C.lean
      [ -f "$pp" ] && [ "$(cat "$PREV/planted/PLANTED_CELL.txt")" = "$SL $PC $C" ] || { echo "PREV has no planted $PL"; exit 1; }
      mkdir -p "$T/planted/$DP/Cells"; cp "$pp" "$T/planted/$DP/Cells/"
      [ "$(diff "$pf" "$pp" | grep -c '^[<>]')" = 2 ] || { echo "PREV plant differs from the module in other than one line"; exit 1; }
      echo "$SL $PC $C" > "$T/planted/.done"; fi
    continue; fi
  grep -q "^$SL	$PC	$C	" "$CL" "$CL2" "$CL3" "$CL4" && ! grep -qs "oom=split" "${CLOUD_OUT:-$G4/bigcell/cloud-results}/${SL}_${PC}_$C.fail" && continue
  case $DU in /*) ;; *) DU=$G4/corner-k16/$DU;; esac
  # moved extracts: jaswal-sp4-data results/g4b-bigcell-dumps/ (project folder near quota); same file name
  [ -s "$DU" ] || DU=${DUMP_MIRROR:-/home/user/jaswal-sp4-data/results/g4b-bigcell-dumps}/$(basename "$DU")
  # or only in git (a jaswal-sp4-data clone at SP4, blobless: the one extract is fetched)
  [ -s "$DU" ] || { bn=$(basename "$DU"); DU=$T/gen/$bn
    git -C "${SP4:-/home/user/sp4}" show "origin/claude/project-thread-c1t2gg:results/g4b-bigcell-dumps/$bn" > "$DU" 2>/dev/null || rm -f "$DU"; }
  # no extract anywhere (12-26: batch 325 failed right after writing the cell's BIGCELL row, before its extract): the
  # cell is left out of this pack and the cloud lists, named here, and taken up once the batch reruns and writes it
  [ -s "$DU" ] || { echo "SKIPPED $SL $PC $C: no dump extract yet ($(basename "$DU"))" >&2; echo "$SL $PC $C" >> "$T/.skipped"; continue; }
  gunzip -c "$DU" | awk -F'\t' -v c="$C" '$2=="OK"{n++; if($1!=c) b=1} END{exit (n!=1 || b)}' || { echo "$DU does not hold exactly $C"; exit 1; }
  if [ ! -f "$T/tree/$DP/Tab.lean" ]; then mkdir -p "$T/tree/$DP/Cells"
    for m in Tab CellTab; do [ -s "$RUNS/slices/$SL/$m.lean" ] || { echo "MISSING $RUNS/slices/$SL/$m.lean"; exit 1; }; cp "$RUNS/slices/$SL/$m.lean" "$T/tree/$DP/"; done; fi
  tb=$T/tree/$DP/Cells/$PC.lean
  if [ ! -f "$tb" ]; then
    REL=$(awk -F'\t' -v s="$SL" -v t="$TY" -v b="$BR" -v c="$CO" '$3==s && $4==t && $5==b && $6==c {print $2}' "$RUNS/SWEEP_QUEUE.tsv")
    [ -n "$REL" ] || { echo "$SL $PC not in SWEEP_QUEUE"; exit 1; }
    python3 -I scripts/jaswal_slices/cells/gen_cells.py "$DEP" "$REL" "$TY" "$BR" "$CO" "$T/gen/t.json" --lean "$tb" --ns "$NS.Cells.$PC" --mod "$MP.Cells.$PC" > "$T/gen/t.log" 2>&1 || { echo "gen_cells $SL $PC failed"; exit 1; }
    for o in "$RUNS/${SL}_$PC/table.lean" "$DP/Cells/$PC.lean"; do [ -f "$o" ] && { cmp -s "$o" "$tb" || { echo "table $SL $PC differs from $o"; exit 1; }; }; done
  fi
  D=$T/gen/d.tsv; gunzip -c "$DU" > "$D"; f=$T/tree/$DP/Cells/${PC}_$C.lean
  G="python3 -I scripts/jaswal_slices/cells/gen_cellfex.py $D $C $f --mod $MP.Cells.${PC}_$C --slice $SL --cells $MP.Cells.$PC --cellns $NS.Cells.$PC --tname $TY --stats $T/gen/$C.json"
  tier=1; form=eval
  $G --eval --max-boxes 2500 > "$T/gen/g" 2>&1 || { tier=2; $G --eval --Br 44 --Bp 60 > "$T/gen/g" 2>&1; } || { tier=3; form=stored
    $G --Br 64 --Bp 80 --wextra 32 --Cm 32 --depth 60 --max-boxes 150000 > "$T/gen/g" 2>&1 || $G --Br 64 --Bp 80 --depth 60 --max-boxes 150000 > "$T/gen/g" 2>&1; } ||
    { echo "$SL $PC $C: generation failed at every tier"; exit 1; }
  scripts/jaswal_slices/cells/k16.sh "$SL" "$f" > "$T/gen/k" 2>&1 || { echo "k16 failed on $f"; exit 1; }
  if cloud "$f"; then rm -f "$f"; rmdir "$T/tree/$DP/Cells" 2>/dev/null; continue; fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$C" "$SL" "$PC" "${ES#est=}" "$tier" "$form" "$(sha256sum "$f" | cut -c1-64)" "$AC" "$MP.Cells.${PC}_$C" >> "$T/CELLS.tsv"
  if [ "$SL $PC $C" = "${PL:-none}" ] || { [ -z "$PL" ] && [ ! -s "$T/planted/.done" ]; }; then
    case $form in eval) pf="--eval --max-boxes 2500"; [ $tier = 2 ] && pf="--eval --Br 44 --Bp 60";; *) pf="--Br 64 --Bp 80 --wextra 32 --Cm 32 --depth 60 --max-boxes 150000";; esac
    p=$T/planted/$DP/Cells/${PC}_$C.lean; mkdir -p "$(dirname "$p")"
    python3 -I scripts/jaswal_slices/cells/gen_cellfex.py $D $C $p --mod $MP.Cells.${PC}_$C --slice $SL --cells $MP.Cells.$PC --cellns $NS.Cells.$PC --tname $TY --stats $T/gen/p.json $pf --plant leaf > "$T/gen/pg" 2>&1 || { echo "plant gen failed"; exit 1; }
    scripts/jaswal_slices/cells/k16.sh "$SL" "$p" > /dev/null 2>&1 || { echo "k16 failed on plant"; exit 1; }
    [ "$(diff "$f" "$p" | grep -c '^[<>]')" = 2 ] || { echo "plant differs from the module in other than one line"; exit 1; }
    echo "$SL $PC $C" > "$T/planted/.done"; fi
done || exit 1
mv "$T/planted/.done" "$T/planted/PLANTED_CELL.txt"; rm -rf "$T/gen"
# the packed cells, the cloud cells and the skipped cells (no extract yet) are, as sets, the list's cells (each once)
comm -3 <(awk -F'\t' 'NR>1 && $3!=""{print $1, $2, $3}' "$BL" | sort -u) \
  <({ cat "$T/.skipped" 2>/dev/null; awk -F'\t' 'NR>1{print $2, $3, $1}' "$T/CELLS.tsv"; awk -F'\t' 'NR==FNR{if(FNR>1 && $3!="") k[$1" "$2" "$3]=1; next} FNR>1 && (($1" "$2" "$3) in k){print $1, $2, $3}' "$BL" "$CL" "$CL2" "$CL3" "$CL4"; } | sort) |
  grep -q . && { echo "packed + cloud cells differ from the list"; exit 1; }
rm -f "$T/.skipped"
n=$(($(wc -l < "$T/CELLS.tsv") - 1))
awk -F'\t' -v bl="$BL" 'FILENAME!=bl{if(FNR>1) k[$1" "$2" "$3]=1; next} FNR==1 || !(($1" "$2" "$3) in k)' "$CL" "$CL2" "$CL3" "$CL4" "$BL" > "$T/BIGCELL.tsv"
( cd "$T" && find . -type f ! -name SHA256SUMS | sort | sed 's|^\./||' | xargs sha256sum > SHA256SUMS )
mkdir -p "$O"; cp -r "$T"/. "$O"/; ( cd "$O" && sha256sum -c --quiet SHA256SUMS ) || { echo "read-back of $O failed"; exit 1; }
echo "packed $n cells into $O (atlas $AC)"
