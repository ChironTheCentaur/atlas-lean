#!/bin/bash
# ckpt_c2302.sh : bucket copy of the c2302 checkpoint dir SAVE (one tar per triple type, written by cell_driver.py).
#   SAVE=<dir> BKT=gs://<bucket>/<prefix> bash ckpt_c2302.sh restore   # before the run: bucket -> SAVE (each tar checked)
#   SAVE=<dir> BKT=... bash ckpt_c2302.sh once                          # one save now
#   SAVE=<dir> BKT=... [EVERY=1800] bash ckpt_c2302.sh loop             # save every 30 min until killed
# A tar is uploaded only from a snapshot copy that `tar tf` reads to the end, so a save taken during an append is
# never torn; the bucket keeps the last good copy. A restart loses at most EVERY seconds of finished cells.
set -u
SAVE=${SAVE:?}; BKT=${BKT:?}; EVERY=${EVERY:-1800}; mkdir -p $SAVE/.snap
once() {
  for f in $SAVE/*.tar $SAVE/heavy_*.txt; do
    [ -f "$f" ] || continue; b=$(basename $f); s=$SAVE/.snap/$b
    cp $f $s.part || continue
    case $b in *.tar) tar tf $s.part > /dev/null 2>&1 || { echo "$(date -u +%TZ) SKIP_TORN $b"; rm -f $s.part; continue; } ;; esac
    mv $s.part $s && gsutil -q cp $s "$BKT/save/$b" && echo "$(date -u +%TZ) SAVED $b $(tar tf $s 2>/dev/null | grep -c '\.done$') cells"
  done
}
case ${1:-} in
  restore) gsutil -q ls "$BKT/save/" > /dev/null 2>&1 || { echo "RESTORE nothing in $BKT/save"; exit 0; }
    for u in $(gsutil ls "$BKT/save/"); do b=$(basename $u)
      [ -s $SAVE/$b ] && { echo "RESTORE keep local $b"; continue; }
      gsutil -q cp $u $SAVE/$b.part && { case $b in *.tar) tar tf $SAVE/$b.part > /dev/null ;; esac; } \
        && mv $SAVE/$b.part $SAVE/$b && echo "RESTORED $b" || { echo "RESTORE_BAD $b"; exit 1; }
    done ;;
  once) once ;;
  loop) while :; do sleep $EVERY; once; done ;;
  *) echo "usage: ckpt_c2302.sh restore|once|loop"; exit 2 ;;
esac
