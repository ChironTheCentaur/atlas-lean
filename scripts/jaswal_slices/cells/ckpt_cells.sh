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
# a cell's files: source, lib/lean (olean, ilean, ir, traces, hashes) and ir/.c(.hash); not ir/*.setup.json (4.9 MB raw,
# lake replays without it: `lake build --no-build` rc 0 with it moved away, rc 3 without the .c or the .ilean)
# a cell split by check (split_cell.py) also has its parts ${PC}_<cid>_D, _R, _P<i>
files() { ls "$DPc/${PC}_$1".lean "$DPc/${PC}_$1"_[DPR]*.lean .lake/build/lib/lean/"$DPc/${PC}_$1".* .lake/build/lib/lean/"$DPc/${PC}_$1"_[DPR]*.* \
  .lake/build/ir/"$DPc/${PC}_$1".* .lake/build/ir/"$DPc/${PC}_$1"_[DPR]*.* 2>/dev/null | grep -v '\.setup\.json$'; }
# live checkpoints of every batch in RUNS (all helpers) are capped at CKPT_CAP_MB (default 1536 = 1.5 GiB: the project
# folder is shared and near its quota); only directories carrying the marker file were written here
MARK=.written_by_ckpt_cells
ckpt_mb() { du -cm "$(dirname "$R")"/*/ckpt/*.tgz 2>/dev/null | tail -1 | cut -f1; }
sha() { sha256sum "$1" | cut -c1-64; }
# the next tar number: one past the largest number in use anywhere (local tars, the index, MOVED.tsv). Until 12-27
# 20:30Z it was the count of local tars, so once archive_ckpt.sh had moved tars away a new save reused a moved tar's
# name (4 batches): its cells were then never fetched back. restore handles those clashes (m<n>.tgz, below).
nextn() { { ls "$K" 2>/dev/null; cut -f3 "$IX" 2>/dev/null; cut -f1 "$K/MOVED.tsv" 2>/dev/null; } | grep -oP '^m?\K[0-9]{4}(?=\.tgz$)' |
  sort -n | tail -1 | awk '{n=$1+0} END{printf "%04d", n+1}'; }
if [ "$OP" = save ]; then
  [ -s "$R/done.tsv" ] || exit 0; [ -f "$R/DONE" ] && exit 0; mkdir -p "$K"; touch "$IX" "$K/$MARK"
  exec 7> "$K/.lock"; flock -n 7 || exit 0
  T=$(mktemp); trap 'rm -f "$T" "$T.l" "$T.b"' EXIT
  # a cell goes in only when its .lean matches done.tsv and its .olean exists (lake finished writing it)
  grep -v '^#' "$R/done.tsv" | while read -r c h; do [ -n "${h:-}" ] || continue; grep -q "^$c	" "$IX" && continue
    f=$DPc/${PC}_$c.lean; [ -f "$f" ] && [ -f ".lake/build/lib/lean/$DPc/${PC}_$c.olean" ] && [ "$(sha "$f")" = "$h" ] && echo "$c $h"
  done > "$T"
  [ -s "$T" ] || exit 0
  o=$K/$(nextn).tgz
  while read -r c h; do files "$c"; done < "$T" > "$T.l"
  tar czf "$o.tmp" -T "$T.l" || { rm -f "$o.tmp"; echo "ckpt: tar failed"; exit 1; }
  # read-back: the tar lists every file, and each cell's .lean in it has its done.tsv sha
  [ "$(tar tzf "$o.tmp" | sort)" = "$(sort "$T.l")" ] || { rm -f "$o.tmp"; echo "ckpt: read-back member list differs"; exit 1; }
  X=$(mktemp -d); tar xzf "$o.tmp" -C "$X" || { rm -rf "$X" "$o.tmp"; echo "ckpt: read-back extract failed"; exit 1; }
  while read -r c h; do [ "$(sha "$X/$DPc/${PC}_$c.lean")" = "$h" ] || { echo "$c"; break; }; done < "$T" > "$T.b"; rm -rf "$X"
  [ -s "$T.b" ] && { rm -f "$o.tmp"; echo "ckpt: read-back sha of $(cat "$T.b") differs"; exit 1; }
  # cap over all batches, held under one lock so two helpers cannot both pass it
  exec 6> "$(dirname "$R")/.ckpt_cap.lock"; flock 6
  u=$(ckpt_mb); nw=$(( ($(stat -c %s "$o.tmp") + 1048575) / 1048576 ))
  # 12-28: cap 2048 -> 8192 -> 16384 MB (8.4 GB live at 11-12Z skipped 3 saves with 13 GiB free) (closes copy big-cell cloud tars into their checkpoints: 3.4 GB in 7 closing batches), and
  # the real limit is the folder's free space: with a fresh FOLDER_FREE (bigcell/FOLDER_FREE, under 2 h old) a save must
  # leave CKPT_FREE_MIN_MB (6144, above the runners' 4 GiB pause line) free
  why=; [ $(( ${u:-0} + nw )) -gt "${CKPT_CAP_MB:-16384}" ] && why="live checkpoints $u MB + $nw MB > cap ${CKPT_CAP_MB:-16384} MB"
  FF=${FOLDER_FREE_FILE:-$(dirname "$(dirname "$R")")/bigcell/FOLDER_FREE}
  if [ -z "$why" ] && read -r fb ft < "$FF" 2>/dev/null && [[ $fb =~ ^[0-9]+$ ]] && fs=$(date -d "$ft" +%s 2>/dev/null) &&
     [ $(( $(date +%s) - fs )) -lt 7200 ] && [ $(( fb / 1048576 - nw )) -lt "${CKPT_FREE_MIN_MB:-6144}" ]; then
    why="folder free $(( fb / 1048576 )) MB - $nw MB < ${CKPT_FREE_MIN_MB:-6144} MB"; fi
  if [ -n "$why" ]; then rm -f "$o.tmp"
    # an error, not a quiet skip (12-27: saves were skipped for 2 h unnoticed): exit 3, ckpt_loop.sh / bigcell_close
    # report it, and (12-28) one alert file per skip in <RUNS>/../ALERTS/ for whoever watches the run
    msg="ckpt: ERROR SKIPPED $SL $PC ($(wc -l < "$T") cells, $nw MB): $why"; echo "$msg"
    AD=${ALERT_DIR:-$(dirname "$(dirname "$R")")/ALERTS}; mkdir -p "$AD" 2>/dev/null &&
      echo "$(date -u +%FT%TZ) $(hostname) $msg" > "$AD/$(date -u +%Y%m%dT%H%M%SZ)_ckpt_skipped_${SL}_${PC}.txt"
    exit 3; fi
  mv "$o.tmp" "$o"; while read -r c h; do printf '%s\t%s\t%s\n' "$c" "$h" "$(basename "$o")"; done < "$T" >> "$IX"
  echo "ckpt: $(wc -l < "$T") cells -> $o"
elif [ "$OP" = drop ]; then
  # delete a checkpoint: only the files save writes (marker, index, lock, <n>.tgz, <n>.tgz.tmp), then the dir if empty
  [ -f "$K/$MARK" ] || exit 0
  rm -f "$K"/[0-9][0-9][0-9][0-9].tgz "$K"/m[0-9][0-9][0-9][0-9].tgz "$K"/[0-9][0-9][0-9][0-9].tgz.tmp "$K/index.tsv" "$K/.lock" "$K/$MARK" "$K/MOVED.tsv"
  rmdir "$K" 2>/dev/null || echo "ckpt: $K not empty after drop (files not written by ckpt_cells.sh kept)"
  echo "ckpt: dropped $SL $PC"
elif [ "$OP" = restore ]; then
  [ -s "$IX" ] || exit 0; nr=0; nb=0
  # tars moved to jaswal-sp4-data (12-27, archive_ckpt.sh: K/MOVED.tsv = tar, git blob sha, path) come back first, each
  # only if its git sha matches; without a checkout (SP4) their cells are rebuilt, as for any missing tar
  if [ -s "$K/MOVED.tsv" ]; then SP4=${SP4:-/home/user/sp4}
    # a moved tar whose name a later save reused (local file with another git sha) comes back as m<n>.tgz
    while IFS=$'\t' read -r t h p; do
      [ -f "$K/$t" ] && [ "$(git hash-object "$K/$t")" = "$h" ] && continue; [ -f "$K/$t" ] && t=m$t; [ -f "$K/$t" ] && continue
      if [ -d "$SP4/.git" ]; then
        git -C "$SP4" cat-file -e "$h" 2>/dev/null || git -C "$SP4" fetch -q origin claude/project-thread-c1t2gg 2>/dev/null
        git -C "$SP4" cat-file blob "$h" > "$K/$t.get" 2>/dev/null && [ "$(git hash-object "$K/$t.get")" = "$h" ] &&
          mv "$K/$t.get" "$K/$t" && echo "ckpt: fetched moved $t" || { rm -f "$K/$t.get"; echo "ckpt: moved $t not fetched (its cells rebuild)"; }
      else echo "ckpt: moved $t, no jaswal-sp4-data checkout at $SP4 (its cells rebuild)"; fi
    done < "$K/MOVED.tsv"; fi
  for o in "$K"/*.tgz; do [ -f "$o" ] || continue; X=$(mktemp -d); tb=$(basename "$o"); tb=${tb#m}
    tar xzf "$o" -C "$X" || { echo "ckpt: cannot read $o"; rm -rf "$X"; continue; }
    awk -F'\t' -v t="$tb" '$3==t{print $1, $2}' "$IX" | while read -r c h; do
      # skipped only when the tree already has every file the tar holds for the cell (12-28, batch 136: ir .c files
      # deleted by hand to free disk never came back, and lake rebuilt the restored parts, one past the box's memory)
      f=$DPc/${PC}_$c.lean; [ -f "$f" ] && [ "$(sha "$f")" = "$h" ] && [ -f ".lake/build/lib/lean/$DPc/${PC}_$c.olean" ] &&
        ( cd "$X" && files "$c" ) | { while read -r p; do [ -e "$p" ] || exit 1; done; } && continue
      [ -f "$X/$f" ] && [ "$(sha "$X/$f")" = "$h" ] || { echo "ckpt-note: $c is not in $o with its sha"; continue; }
      ( cd "$X" && files "$c" ) | while read -r p; do mkdir -p "$(dirname "$p")"; cp -p "$X/$p" "$p"; done; echo "$c"
    done; rm -rf "$X"; done > "$R/ckpt_restore.log" 2>&1
  # a problem is a listed cell that no tar restored (a tar name can hold two saves' cells, so a miss in one is a note)
  while IFS=$'\t' read -r c h t; do f=$DPc/${PC}_$c.lean; [ -f "$f" ] && [ "$(sha "$f")" = "$h" ] && [ -f ".lake/build/lib/lean/$DPc/${PC}_$c.olean" ] ||
    echo "ckpt: $c (index $t) not restored from any checkpoint tar"; done < "$IX" >> "$R/ckpt_restore.log"
  echo "ckpt: restored $(grep -vc '^ckpt' "$R/ckpt_restore.log") cells ($(grep -c '^ckpt:' "$R/ckpt_restore.log") problems)"
fi
