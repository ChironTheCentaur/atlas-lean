#!/bin/bash
# Save the local cell state (markers + module tarballs) to the project folder as ONE tar (file-count cap).
# Restore after a lost disk: mkdir -p /home/user/w/state && tar xzf $DEST -C /home/user/w/state
DEST=${BUNDLE_DEST:-/mnt/project-files/board-1215-sidework/BB7-T2a/c2720/state-le.tgz}
cd /home/user/w/state || exit 1
tar czf /home/user/w/state-le.tgz.new cells-v2 || exit 1
n1=$(find cells-v2 -type f | wc -l); n2=$(tar tzf /home/user/w/state-le.tgz.new | grep -vc '/$')
[ "$n1" = "$n2" ] || { echo "BUNDLE MISMATCH $n1 $n2"; exit 1; }
cp /home/user/w/state-le.tgz.new $DEST.part && mv $DEST.part $DEST
n3=$(tar tzf $DEST | grep -vc '/$'); [ "$n3" = "$n1" ] && echo "bundled $n1 files $(date -u +%H:%MZ)" > /home/user/w/last_bundle || echo "BUNDLE READBACK FAIL $n3"
