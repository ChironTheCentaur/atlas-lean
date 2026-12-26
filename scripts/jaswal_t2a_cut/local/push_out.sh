#!/bin/bash
# Push every finished cloud cell's build outputs to jaswal-sp4-data claude/project-thread-sgoqlv c2720/out/<F>/<T>/,
# in commits of about 300 MB, for the assembly machine (assemble_c2720.sh). Restart-safe: a tar already in HEAD is skipped.
# Each push is read back (ls-remote == HEAD); staged tars are deleted from the worktree after their commit is pushed.
set -u
R=/home/user/jaswal-sp4-data; S=/home/user/w/outstage
TR="

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01HBkseFN8WCCsZut5degXrv"
cd $R || exit 1
if git log -1 --format=%s | grep -q '^SNAPSHOT'; then git reset -q --soft HEAD~1; git reset -q; fi
push() {
  for i in 1 2 3 4; do
    git push -q --force-with-lease origin claude/project-thread-sgoqlv 2>/dev/null && \
    [ "$(git ls-remote origin refs/heads/claude/project-thread-sgoqlv | cut -f1)" = "$(git rev-parse HEAD)" ] && return 0
    sleep $((i*10))
  done; return 1
}
for F in ${FILES:-le ge}; do
  git ls-tree -r --name-only HEAD c2720/out/$F 2>/dev/null | sed 's#.*/##; s/\.tgz.*//' | sort -u > /tmp/po_have.txt
  rm -rf $S; mkdir -p $S
  SKIPF=/tmp/po_have.txt bash /home/user/w/gen/pack_out.sh $F $S | tail -1
  files=$(cd $S && ls */* | sort); acc=0; batch=()
  for f in $files; do
    c=$(basename $f | sed 's/\.tgz.*//'); grep -qx "$c" /tmp/po_have.txt && continue
    mkdir -p $R/c2720/out/$F/$(dirname $f); mv $S/$f $R/c2720/out/$F/$f; batch+=(c2720/out/$F/$f)
    acc=$((acc + $(stat -c %s $R/c2720/out/$F/$f)))
    if [ $acc -gt 300000000 ]; then
      git add "${batch[@]}"; git commit -q -m "c2720 cell build outputs ($F, ${#batch[@]} tars)$TR"
      push || { echo "PUSH FAILED"; exit 1; }; echo "pushed $(git rev-parse --short HEAD) $F ${#batch[@]}"
      rm -f "${batch[@]/#/$R/}"; batch=(); acc=0
    fi
  done
  if [ ${#batch[@]} -gt 0 ]; then
    git add "${batch[@]}"; git commit -q -m "c2720 cell build outputs ($F, ${#batch[@]} tars)$TR"
    push || { echo "PUSH FAILED"; exit 1; }; echo "pushed $(git rev-parse --short HEAD) $F ${#batch[@]}"
    rm -f "${batch[@]/#/$R/}"
  fi
done
rm -rf $S
echo "OUT DONE $(git rev-parse HEAD) $(git ls-tree -r --name-only HEAD c2720/out | wc -l) files"
