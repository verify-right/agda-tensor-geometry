#!/bin/bash
# Bounded concurrent Agda check.   usage: agda-check.sh [--bulk|--refresh] FILE.agda [more agda args]
#  - at most $NSLOTS (default 2) Agda processes at once, each with +RTS -M$MEM (default 6G)
#  - one check per working tree (nearest parent with a .agda-lib) at a time
#  - checks hold the shared-dependency lock shared; --refresh (rebuild stale dependencies) holds it exclusively
#  - short checks have priority; --bulk (whole-library sweeps) starts only when no live short check waits
#  - slot 0 also takes the legacy /tmp/agda-research.lock until all old callers are gone ($LEGACY=0 to skip)
#  - a check starts only when MemAvailable >= MEM + 2 GB
#  - waiting time and compile time are logged separately to $AGDA_CHECK_LOG
# Exit status is that of Agda (251 = heap exhausted, 124 = timeout).
AGDA=${AGDA:-$HOME/.local/opt/agda/281cb2a545/bin/agda}
NSLOTS=${NSLOTS:-2}; MEM=${MEM:-6G}; LIMIT=${LIMIT:-300}; LEGACY=${LEGACY:-1}
DIR=/tmp/agda-slots; LOG=${AGDA_CHECK_LOG:-$HOME/agda_research/agda-check-times.tsv}
mkdir -p $DIR/short; mode=short; LIMIT_SET=${LIMIT+x}
case "$1" in --bulk) mode=bulk; [ -z "$LIMIT_ENV" ] && LIMIT=1500; shift;; --refresh) mode=refresh; shift;; esac
root=$(pwd -P); while [ "$root" != / ] && ! ls "$root"/*.agda-lib >/dev/null 2>&1; do root=$(dirname "$root"); done
[ "$root" = / ] && root=$(pwd -P)
key=$(echo "$root" | md5sum | cut -c1-12)
need_kb=$(( ${MEM%G} * 1048576 + 2097152 ))
t0=$(date +%s.%N); me=$DIR/short/$(date +%s%N).$$.$key
trap 'rm -f $me $DIR/rss.$$' EXIT
live_short() {                                   # live waiting short checks; drops markers of dead processes
  local f p n=0
  for f in $DIR/short/*; do [ -e "$f" ] || continue; p=$(basename $f | cut -d. -f2)
    if kill -0 "$p" 2>/dev/null; then n=$((n+1)); else rm -f "$f"; fi; done; echo $n; }
older_free() {                                   # older live waiters whose tree is currently free
  local f b p k n=0
  for f in $(ls $DIR/short 2>/dev/null | sort); do b=$DIR/short/$f; [ "$b" = "$me" ] && break
    p=$(echo $f | cut -d. -f2); k=$(echo $f | cut -d. -f3); kill -0 $p 2>/dev/null || { rm -f $b; continue; }
    ( exec 5>$DIR/tree.$k.lock; flock -n 5 ) && n=$((n+1)); done; echo $n; }
[ $mode != bulk ] && : > $me
got=
while [ -z "$got" ]; do
  if [ $mode = bulk ]; then while [ "$(live_short)" != 0 ]; do sleep 5; done; fi   # before any lock: no deadlock
  if [ $mode != bulk ] && [ "$(older_free)" -ge $NSLOTS ]; then sleep 1; continue; fi   # first come, first served
  exec 8>$DIR/tree.$key.lock; flock 8
  for i in $(seq 0 $((NSLOTS-1))); do
    exec 9>$DIR/slot$i.lock
    if flock -n 9; then got=$i; break; fi
  done
  if [ -n "$got" ] && [ "$got" = 0 ] && [ $LEGACY = 1 ]; then
    exec 7>/tmp/agda-research.lock; flock -n 7 || { exec 7>&-; exec 9>&-; got=; }
  fi
  if [ -n "$got" ] && [ $mode = bulk ] && [ "$(live_short)" != 0 ]; then exec 9>&- 7>&-; got=; fi
  if [ -n "$got" ] && [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt $need_kb ]; then exec 9>&- 7>&-; got=; fi
  if [ -z "$got" ]; then exec 8>&-; sleep 2; fi
done
exec 6>$DIR/deps.lock; if [ $mode = refresh ]; then flock 6; else flock -s 6; fi
rm -f $me; t1=$(date +%s.%N)
/usr/bin/time -f "%M" -o $DIR/rss.$$ timeout $LIMIT $AGDA --safe --without-K +RTS -M$MEM -RTS "$@"
rc=$?; t2=$(date +%s.%N)
printf "%s\t%s\t%s\twait=%.1f\trun=%.1f\trss_kb=%s\tslot=%s\tmode=%s\texit=%s\n" "$(date +%FT%T)" "$root" "${@: -1}" \
  "$(echo "$t1 - $t0" | bc)" "$(echo "$t2 - $t1" | bc)" "$(tail -1 $DIR/rss.$$ 2>/dev/null)" "$got" "$mode" "$rc" >> $LOG
exit $rc
