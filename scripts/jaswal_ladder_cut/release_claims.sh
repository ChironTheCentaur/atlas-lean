#!/bin/bash
# Release pair claims so that any stream may take them at once (pause / container hand-back). Stop the streams that
# hold them first. Writes "released 0" into claims/<pair>/hb (an hb of epoch 0 is stale for run_queue.sh); never
# removes anything. usage: release_claims.sh [--mine] [PAIR ...]   (PAIR e.g. F23_4_001; --mine: every claim whose hb
# names this container, i.e. starts with "$(hostname)-<boot id>-")
: "${LCUT_SAVE:?set LCUT_SAVE}"
CL=$LCUT_SAVE/claims
ME="$(hostname)-$(cut -c1-8 /proc/sys/kernel/random/boot_id)-"
PAIRS=()
for a in "$@"; do
  if [ "$a" = --mine ]; then
    for d in "$CL"/*/; do grep -q "^$ME" "$d/hb" 2>/dev/null && PAIRS+=("$(basename "$d")"); done
  else PAIRS+=("$a"); fi
done
for p in "${PAIRS[@]}"; do
  [ -d "$CL/$p" ] || { echo "no claim $p"; continue; }
  echo "released 0" > "$CL/$p/hb.rel" && mv -f "$CL/$p/hb.rel" "$CL/$p/hb" && echo "RELEASED $p"
done
