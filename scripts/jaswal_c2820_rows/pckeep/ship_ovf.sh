#!/bin/bash
# Ship one packed cell output to the overflow repo (jaswal-sp4-data is near its size quota, 12-28), in the layout
# gather_2820.py reads: one parentless branch c2820/<F>_<T>_<CID> holding c2820/out/<F>/<T>/<CID>.tgz (<= 95 MB) or
# <CID>.tgz.partNN (90 MB) + SHA256SUMS.parts, and SHA256SUMS (the whole tgz's sha256) either way.
# usage: ship_ovf.sh TGZ F T CID [URL]   URL default https://github.com/ChironTheCentaur/jaswal-sp4-data-5.git
#   (attach that repo to your session first, with push access). The repo is never cloned: the commit is built in an
#   empty `git init` and pushed. Read back: the remote branch's commit, and every blob sha of its tree (gh api for
#   github.com, git ls-remote/ls-tree for a local test repo) equal to the local commit's. Rerun-safe: a branch already
#   holding the same tree is a no-op; one holding a different tree is refused (branches there cannot be deleted).
# On success appends "ovf5 <branch> <F> <T> <CID> <commit> <sha256>" to $R2820_ROOT/OVERFLOW.txt and prints SHIPPED.
set -eu
TGZ=$(readlink -f "$1"); F=$2; T=$3; C=$4; URL=${5:-https://github.com/ChironTheCentaur/jaswal-sp4-data-5.git}
R=${R2820_ROOT:-/mnt/project-files/board-1215-sidework/BB7-rootb/c2820}
BR=c2820/${F}_${T}_$C; D=c2820/out/$F/$T
tar tzf "$TGZ" > /dev/null
H=$(sha256sum "$TGZ" | cut -d' ' -f1)
W=$(mktemp -d); cd $W; git init -q; git checkout -q -b x; mkdir -p $D
if [ $(stat -c %s "$TGZ") -gt 95000000 ]; then
  split -b 90M -d -a 2 "$TGZ" $D/$C.tgz.part
  [ "$(cat $D/$C.tgz.part* | sha256sum | cut -d' ' -f1)" = "$H" ] || { echo "rejoin sha mismatch"; exit 1; }
  (cd $D && sha256sum $C.tgz.part* > SHA256SUMS.parts)
else cp "$TGZ" $D/$C.tgz; fi
echo "$H  $C.tgz" > $D/SHA256SUMS
for f in $D/*; do [ $(stat -c %s $f) -le 95000000 ] || { echo "file over 95 MB: $f"; exit 1; }; done
git add c2820
GIT_AUTHOR_DATE=2026-12-28T00:00:00Z GIT_COMMITTER_DATE=2026-12-28T00:00:00Z git -c user.name="${GIT_AUTHOR_NAME:-c2820 helper}" -c user.email=noreply@anthropic.com \
  commit -q -m "c2820 cell build outputs: $F $T $C

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"
mine=$(git rev-parse HEAD); tree=$(git rev-parse HEAD^{tree})
git ls-tree -r HEAD | awk '{print $3, $4}' | sort > want.txt
remote_tip() { git ls-remote "$URL" refs/heads/$BR | cut -f1; }
readback() {  # $1 commit: its tree's (blob path) list -> got.txt
  case $URL in https://github.com/*)
    rp=${URL#https://github.com/}; rp=${rp%.git}
    gh api "repos/$rp/git/commits/$1" --jq .tree.sha > rtree.txt
    gh api "repos/$rp/git/trees/$1?recursive=1" --jq '.tree[] | select(.type=="blob") | "\(.sha) \(.path)"' | sort > got.txt ;;
  *) git fetch -q "$URL" $1 && git rev-parse $1^{tree} > rtree.txt && git ls-tree -r $1 | awk '{print $3, $4}' | sort > got.txt ;;
  esac
}
old=$(remote_tip)
if [ -n "$old" ]; then
  readback $old
  if [ "$(cat rtree.txt)" = "$tree" ] && cmp -s want.txt got.txt; then mine=$old
  else echo "REFUSED: $BR already exists with a different tree (branches cannot be deleted there)"; exit 1; fi
else
  for i in 1 2 3 4 5; do git push -q "$URL" HEAD:refs/heads/$BR && break; sleep $((i*30)); done
  [ "$(remote_tip)" = "$mine" ] || { echo "PUSH FAILED or not read back ($W kept)"; exit 1; }
  readback $mine
  [ "$(cat rtree.txt)" = "$tree" ] && cmp -s want.txt got.txt || { echo "READBACK MISMATCH ($W kept)"; diff want.txt got.txt | head; exit 1; }
fi
grep -q " $BR $F $T $C $mine " $R/OVERFLOW.txt 2>/dev/null || echo "ovf5 $BR $F $T $C $mine $H" >> $R/OVERFLOW.txt
echo "SHIPPED $F $T $C $H branch=$BR commit=${mine:0:12} files=$(wc -l < want.txt)"
cd /; rm -rf $W
