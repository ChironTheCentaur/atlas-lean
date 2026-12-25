#!/usr/bin/env bash
# Checkpoint of a running piece's built cells (restart-proof: done.tsv alone only restores the pass list, so a new
# container rebuilt every cell of an unfinished batch; a degree-16 batch is hours of builds).
#   ckpt_cells.sh save    R ROOT SL PC   cells of R/done.tsv not yet in R/ckpt/index.tsv -> one new R/ckpt/<n>.tgz
#                                         (source + .lake/build lib/lean and ir files of each cell); the tar is read
#                                         back (every member present, sha of each .lean = its done.tsv sha) before
#                                         its cells go into the index. Append-only: earlier tars are not rewritten.
#   ckpt_cells.sh restore R ROOT SL PC   untar every listed tar into ROOT, for each cell whose .lean is absent or
#                                         differs; a cell is restored only if its .lean sha equals done.tsv's.
# The checkpoint goes with the piece: run_piece3.sh deletes R/ckpt once the piece is DONE (cells.tgz + modules kept).
set -u
OP=$1; R=$2; ROOT=$3; SL=$4; PC=$5
DPc=MathlibExt/Geometry/SpherePackingDimensionFour/Cases/Pairs/T2f/Slices/$SL/Cells
K=$R/ckpt; IX=$K/index.tsv; cd "$ROOT" || exit 1
files() { ls "$DPc/${PC}_$1.lean" .lake/build/lib/lean/"$DPc/${PC}_$1".* .lake/build/ir/"$DPc/${PC}_$1".* 2>/dev/null; }
sha() { sha256sum "$1" | cut -c1-64; }
if [ "$OP" = save ]; then
  [ -s "$R/done.tsv" ] || exit 0; mkdir -p "$K"; touch "$IX"
  exec 7> "$K/.lock"; flock -n 7 || exit 0
  T=$(mktemp); trap 'rm -f "$T" "$T.l" "$T.b"' EXIT
  # a cell goes in only when its .lean matches done.tsv and its .olean exists (lake finished writing it)
  grep -v '^#' "$R/done.tsv" | while read -r c h; do [ -n "${h:-}" ] || continue; grep -q "^$c	" "$IX" && continue
    f=$DPc/${PC}_$c.lean; [ -f "$f" ] && [ -f ".lake/build/lib/lean/$DPc/${PC}_$c.olean" ] && [ "$(sha "$f")" = "$h" ] && echo "$c $h"
  done > "$T"
  [ -s "$T" ] || exit 0
  n=$(ls "$K"/*.tgz 2>/dev/null | wc -l); o=$K/$(printf '%04d' $((n + 1))).tgz
  while read -r c h; do files "$c"; done < "$T" > "$T.l"
  tar czf "$o.tmp" -T "$T.l" || { rm -f "$o.tmp"; echo "ckpt: tar failed"; exit 1; }
  # read-back: the tar lists every file, and each cell's .lean in it has its done.tsv sha
  [ "$(tar tzf "$o.tmp" | sort)" = "$(sort "$T.l")" ] || { rm -f "$o.tmp"; echo "ckpt: read-back member list differs"; exit 1; }
  X=$(mktemp -d); tar xzf "$o.tmp" -C "$X" || { rm -rf "$X" "$o.tmp"; echo "ckpt: read-back extract failed"; exit 1; }
  while read -r c h; do [ "$(sha "$X/$DPc/${PC}_$c.lean")" = "$h" ] || { echo "$c"; break; }; done < "$T" > "$T.b"; rm -rf "$X"
  [ -s "$T.b" ] && { rm -f "$o.tmp"; echo "ckpt: read-back sha of $(cat "$T.b") differs"; exit 1; }
  mv "$o.tmp" "$o"; while read -r c h; do printf '%s\t%s\t%s\n' "$c" "$h" "$(basename "$o")"; done < "$T" >> "$IX"
  echo "ckpt: $(wc -l < "$T") cells -> $o"
elif [ "$OP" = restore ]; then
  [ -s "$IX" ] || exit 0; nr=0; nb=0
  for o in "$K"/*.tgz; do [ -f "$o" ] || continue; X=$(mktemp -d)
    tar xzf "$o" -C "$X" || { echo "ckpt: cannot read $o"; rm -rf "$X"; continue; }
    awk -F'\t' -v t="$(basename "$o")" '$3==t{print $1, $2}' "$IX" | while read -r c h; do
      f=$DPc/${PC}_$c.lean; [ -f "$f" ] && [ "$(sha "$f")" = "$h" ] && [ -f ".lake/build/lib/lean/$DPc/${PC}_$c.olean" ] && continue
      [ "$(sha "$X/$f")" = "$h" ] || { echo "ckpt: $c in $o has the wrong sha, not restored"; continue; }
      ( cd "$X" && files "$c" ) | while read -r p; do mkdir -p "$(dirname "$p")"; cp -p "$X/$p" "$p"; done; echo "$c"
    done; rm -rf "$X"; done > "$R/ckpt_restore.log" 2>&1
  echo "ckpt: restored $(grep -vc '^ckpt:' "$R/ckpt_restore.log") cells ($(grep -c '^ckpt:' "$R/ckpt_restore.log") problems)"
fi
