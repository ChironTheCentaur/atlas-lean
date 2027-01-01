#!/bin/bash
# Move verified batch tars out of the project folder into a GitHub results branch (project folder near its cap).
# For each ROOT/batches/*.tar: copy into the results checkout, commit, push, then confirm the pushed blob id equals
# `git hash-object` of the project-folder file before deleting that file. Any failure stops with exit 1, deleting nothing
# further. Appends "<tar> <blob> <commit>" to ROOT/batches/MOVED.txt (small text).
# usage: move_batches.sh REPO_CHECKOUT   (branch already checked out; R2820_ROOT)
set -euo pipefail
R=${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}; G=$1; D=c2820_batches
cd "$G"; mkdir -p $D
# only this writer's tars (b_<writer id>_<epoch>.tar, id from $R2820_WORK/.writer_id): two containers moving the same
# tars raced; R2820_MOVE_ALL=1 moves every writer's tars
W=; [ "${R2820_MOVE_ALL:-0}" != 1 ] && [ -s "${R2820_WORK:-/home/user/w}/.writer_id" ] && W=$(cat "${R2820_WORK:-/home/user/w}/.writer_id")
shopt -s nullglob; if [ -n "$W" ]; then tars=("$R"/batches/b_"$W"_*.tar); else tars=("$R"/batches/*.tar); fi; [ ${#tars[@]} -eq 0 ] && { echo "nothing to move"; exit 0; }
for t in "${tars[@]}"; do cp "$t" $D/; done
git add $D; git commit -q -m "c2820: batch tars moved from the project folder ($(date -u +%FT%TZ))

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01HBkseFVmsbpDjSZbdHnpY8" || true
br=$(git rev-parse --abbrev-ref HEAD)
for i in 1 2 3 4; do git -c push.negotiate=false push -q origin "$br" && break; sleep $((i*10)); [ $i = 4 ] && { echo "PUSH FAILED"; exit 1; }; done
git fetch -q origin "$br"; c=$(git rev-parse FETCH_HEAD)
for t in "${tars[@]}"; do b=$(basename "$t"); want=$(git hash-object "$t"); got=$(git rev-parse "FETCH_HEAD:$D/$b")
  if [ "$want" != "$got" ]; then echo "MISMATCH $b $want $got"; exit 1; fi
  echo "$b $got $c" >> "$R/batches/MOVED.txt"; rm -- "$t"; done
echo "moved ${#tars[@]} tars -> $br @ $c"
