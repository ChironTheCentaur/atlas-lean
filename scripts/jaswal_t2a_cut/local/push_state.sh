#!/bin/bash
# Every 30 min (watch.sh): push cell state to jaswal-sp4-data branch claude/project-thread-sgoqlv.
#  - c2720/cells-v2 (markers + finished-cell module tars): normal commits, kept.
#  - c2720/inprog/<F>_<cell>.tgz (unfinished cells: search result + built module outputs): ONE commit "SNAPSHOT" at the
#    tip, replaced on every push (force-with-lease on my own branch), so history does not grow. Restore: tar xzf X -C /
# A failed push (4 tries) writes /home/user/w/PUSH_FAILED and stops the runners.
set -u
R=/home/user/jaswal-sp4-data; cd $R || exit 1
TR="

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01HBkseFN8WCCsZut5degXrv"
if git log -1 --format=%s | grep -q '^SNAPSHOT'; then git reset -q --soft HEAD~1; git reset -q; fi
rm -rf c2720/inprog
cp -r /home/user/w/state/cells-v2 c2720/; git add c2720/cells-v2
git diff --cached --quiet || git commit -q -m "c2720 cells: state at $(date -u +%H:%MZ)$TR"
bash /home/user/w/gen/inprog_repo.sh; git add c2720/inprog 2>/dev/null
git diff --cached --quiet || git commit -q -m "SNAPSHOT c2720 in-progress cells at $(date -u +%H:%MZ) (replaced every 30 min)$TR"
for i in 1 2 3 4; do
  git push -q --force-with-lease origin claude/project-thread-sgoqlv 2>/dev/null && \
  [ "$(git ls-remote origin refs/heads/claude/project-thread-sgoqlv | cut -f1)" = "$(git rev-parse HEAD)" ] && \
  { echo "pushed $(git rev-parse --short HEAD) $(date -u +%H:%MZ)"; rm -f /home/user/w/PUSH_FAILED; exit 0; }
  sleep $((i*10)); git fetch -q origin claude/project-thread-sgoqlv
done
echo "PUSH FAILED $(date -u +%H:%MZ)" | tee /home/user/w/PUSH_FAILED
pkill -f run_ge.sh; pkill -f run_ge2.sh; pkill -f cell_driver.py; exit 1
