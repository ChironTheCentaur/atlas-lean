#!/bin/bash
# run_file.sh N m [workers] : one box file end to end in this container, restart-proof.
#   claims the file in $SAVE/claims, runs the driver with 1 or 2 workers (split by chart type), then retries, alone,
#   the charts a worker lost for memory, and releases the claim. Rerun the same command after a restart.
# Env: DEP, SAVE (a folder that outlives the container); LADDER_MAXBOX (default here 200000).
. $(dirname $0)/env.sh
N=$1; m=$2; W=${3:-2}; NAME=F${N}_$m
: ${SAVE:?set SAVE to a folder that outlives this container}
export SAVE LADDER_MAXBOX=${LADDER_MAXBOX:-200000}
# the hostname is the same in every cloud container, so the owner name is random and kept in $HOME
[ -f $HOME/.ladder_owner ] || echo "w$(od -An -N4 -tx4 /dev/urandom | tr -d ' ')" > $HOME/.ladder_owner
OWNER=${OWNER:-$(cat $HOME/.ladder_owner)}
C=$SAVE/claims/$NAME; mkdir -p $SAVE/claims $RUNS/$NAME
now=$(date +%s)
if [ -f $C ]; then
  read who hb < $C
  if [ "$who" != "$OWNER" ] && [ "$hb" != done ] && [ $((now - hb)) -lt 1800 ]; then echo "CLAIMED by $who ($((now - hb)) s ago)"; exit 3; fi
  if [ "$hb" = done ]; then echo "DONE already ($who)"; exit 0; fi
fi
echo "$OWNER $now" > $C; sleep 12
read who hb < $C; [ "$who" = "$OWNER" ] || { echo "lost the claim to $who"; exit 3; }
( while kill -0 $$ 2>/dev/null; do echo "$OWNER $(date +%s)" > $C; sleep 120; done ) & HB=$!
trap 'kill $HB 2>/dev/null; pkill -P $$ 2>/dev/null; read a b < $C; [ "$b" = done ] || echo "$OWNER 0" > $C' EXIT
trap 'exit 143' TERM INT
D="python3 -I $KIT/driver_ladder.py $N $m"
$D --limit 0 > $RUNS/$NAME/prep.log 2>&1 || { tail -3 $RUNS/$NAME/prep.log; exit 1; }      # prep (and restore) once
if [ $W = 2 ]; then
  $D --types t000,t001 >> $RUNS/$NAME/w1.log 2>&1 & A=$!
  $D --types t111,t011 >> $RUNS/$NAME/w2.log 2>&1 & B=$!
  wait $A $B
else
  $D >> $RUNS/$NAME/w1.log 2>&1
fi
$D --retry-oom > $RUNS/$NAME/last.log 2>&1
tail -1 $RUNS/$NAME/last.log
if tail -1 $RUNS/$NAME/last.log | grep -q '"missing": \[\]'; then echo "$OWNER done" > $C; echo "FILE_DONE $NAME"; else echo "FILE_PARTIAL $NAME"; fi
