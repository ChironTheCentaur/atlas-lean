#!/bin/bash
# Ship one packed cell output over GitHub's 100 MB file limit as split parts, in the layout gather_2820.py joins
# (the PC's split packs): c2820/out/<F>/<T>/<cid>.tgz.partNN (90 MB) + SHA256SUMS.parts + SHA256SUMS lines.
# usage: ship_big.sh TGZ F T CID JSD      (JSD: your jaswal-sp4-data checkout, on your branch, nothing else using it)
# Checks before commit: the parts re-join to bytes equal to TGZ (sha256), and TGZ opens as a gzip tar.
# Pushes until the remote branch equals HEAD (read back). Rerun-safe: an existing identical part set is a no-op.
set -eu
TGZ=$1; F=$2; T=$3; C=$4; JSD=$5
D=c2820/out/$F/$T
tar tzf "$TGZ" > /dev/null
H=$(sha256sum "$TGZ" | cut -d' ' -f1)
cd "$JSD"; BR=$(git rev-parse --abbrev-ref HEAD); mkdir -p $D
[ -e $D/$C.tgz ] && { echo "a whole $D/$C.tgz exists: remove it first"; exit 1; }
rm -f $D/$C.tgz.part*
split -b 90M -d -a 2 "$TGZ" $D/$C.tgz.part
[ "$(cat $D/$C.tgz.part* | sha256sum | cut -d' ' -f1)" = "$H" ] || { echo "rejoin sha mismatch"; exit 1; }
touch $D/SHA256SUMS $D/SHA256SUMS.parts
grep -v " $C\.tgz\.part" $D/SHA256SUMS.parts > $D/.p || true
(cd $D && sha256sum $C.tgz.part*) >> $D/.p; mv $D/.p $D/SHA256SUMS.parts
grep -v " $C\.tgz$" $D/SHA256SUMS > $D/.s || true
echo "$H  $C.tgz" >> $D/.s; mv $D/.s $D/SHA256SUMS
git add $D/$C.tgz.part* $D/SHA256SUMS $D/SHA256SUMS.parts
git diff --cached --quiet || git commit -q -m "c2820 cell build outputs: $F $T $C (split, $(ls $D/$C.tgz.part* | wc -l) parts)

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"
for i in $(seq 1 20); do
  git push -q origin HEAD:refs/heads/$BR && [ "$(git ls-remote origin refs/heads/$BR | cut -f1)" = "$(git rev-parse HEAD)" ] && { echo "SHIPPED $F $T $C $H parts=$(ls $D/$C.tgz.part* | wc -l) tip=$(git rev-parse --short=12 HEAD)"; exit 0; }
  sleep $((i*30))
done
echo "PUSH FAILED (local commit kept)"; exit 1
