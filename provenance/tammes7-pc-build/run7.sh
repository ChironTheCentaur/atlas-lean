#!/usr/bin/env bash
# Tammes N=7 build driver. Resumable: lake skips modules that are already built.
# Runs as systemd unit tammes7 (see keepalive7.sh). Progress: status.log. Terminal lines: ALLDONE / ABORTED.
set -u
. /root/atlas-tammes7/claimlib.sh   # modules the spot VM is building (claims.txt)
export ELAN_HOME=/opt/elan XDG_CACHE_HOME=/opt/cache HOME=/root PATH=/opt/elan/bin:/usr/local/bin:/usr/bin:/bin
R=/root/atlas-tammes7; cd "$R" || exit 1
ST=$R/status.log; LOGS=$R/logs7; mkdir -p "$LOGS"
exec 9>"$R/run7.lock"; flock -n 9 || { echo "another run7.sh holds the lock"; exit 0; }
P=MathlibExt.Geometry.Spherical; B=$P.BachocVallentinTammes7
WORKERS=6; MAXFAIL=2
NEED_KB=$(( (8+3)*1024*1024 ))          # start a worker only if 8 GB stays free after its 3 GB
say(){ echo "$(date -u +%FT%TZ) $*" >> "$ST"; }
fails(){ grep -cE " $1 exit=[1-9]" "$ST"; }   # a restart leaves no exit line, so it never counts
build(){ # module
  local m=$1 t0=$SECONDS rc
  say "$m start"
  nice -n 10 lake build "$m" >> "$LOGS/$m.log" 2>&1 9>&-; rc=$?
  say "$m exit=$rc seconds=$((SECONDS-t0))"
  return $rc
}
giveup(){ # modules: abort for good once one has failed MAXFAIL times, else let the keepalive retry
  local m
  for m in "$@"; do [ "$(fails "$m")" -ge $MAXFAIL ] && { say "ABORTED $m failed $MAXFAIL times, see logs7/$m.log"; exit 1; }; done
  say "STOPPED with failures, keepalive will retry"; exit 1
}
say "RUN start pid=$$ head=$(git rev-parse HEAD) dirty=$(git status --porcelain -uno | wc -l)"

build $B"Data" || giveup $B"Data"

pool=(); for i in $(seq -w 0 17); do pool+=("${B}Psd$i"); done
pool+=("${B}Blk1" "${B}Blk2" "${B}Tri" "${B}TwoR")
slot(){ # wait for a free worker slot and memory, then build in the background
  while :; do
    n=$(jobs -rp | wc -l); avail=$(awk '/MemAvailable/{print $2}' /proc/meminfo)
    [ "$n" -lt $WORKERS ] && { [ "$avail" -gt $NEED_KB ] || [ "$n" -eq 0 ]; } && break
    sleep 10
  done
  build "$1" &
  sleep 20      # let the new worker's memory show up before the next check
}
later=()
for m in "${pool[@]}"; do if claimed "$m"; then later+=("$m"); say "$m claimed by the spot VM, not started here"; else slot "$m"; fi; done
wait
while pending; do sleep 60; done     # fetch7 ends a claim once the module is installed here, or the VM gave up on it
for m in "${later[@]}"; do slot "$m"; done   # installed modules are no-ops for lake
wait
bad=(); for m in "${pool[@]}"; do tac "$ST" | grep -m1 -E " $m exit=" | grep -q "exit=0 " || bad+=("$m"); done

for s in TwoP0 TwoP1 TwoP2 TwoF; do build "$B$s" || bad+=("$B$s"); done
[ ${#bad[@]} -eq 0 ] || giveup "${bad[@]}"

for m in "$B" "$P.TammesSmall"; do build "$m" || giveup "$m"; done

printf 'import %s\n#print axioms MathlibExt.Geometry.BachocVallentin.tammes7\n' "$P.TammesSmall" > ax7.lean
lake env lean ax7.lean > ax7.out 2>&1; rc=$?
say "AXIOMS lean-exit=$rc"; cat ax7.out >> "$ST"
if bash "$R/axcheck7.sh" ax7.out MathlibExt.Geometry.BachocVallentin.tammes7; then say "AXIOMS verdict=STANDARD_ONLY"
else say "AXIOMS verdict=BAD"; say "ABORTED axiom check"; exit 1; fi
say "ALLDONE"
