#!/bin/bash
# Bounded concurrent Agda check.   usage: agda-check.sh [--bulk|--refresh] FILE.agda [more agda args]
#  - at most $NSLOTS (default 4) checks at once, one per working tree (nearest parent with a .agda-lib)
#  - heap limit $MEM: by default 3G, or 6G if the last check of FILE used more than 2.2 GB; a check that
#    exhausts the automatic 3G is repeated once with 6G
#  - a check starts only if free memory, less what running checks may still claim, covers MEM + 2.5 GB
#  - short checks go first come, first served; --bulk (whole-library sweeps) starts only when none
#    could start instead
#  - checks share the dependency lock; --refresh (rebuild stale shared dependencies) holds it alone. A check
#    that cannot get this lock gives its slot back. --refresh gives up after $REFRESH_WAIT seconds (default 900)
#  - slot 0 also takes the legacy /tmp/agda-research.lock ($LEGACY=0 to skip)
#  - $LIMIT seconds stop a runaway check (default 300, --bulk 1500); LIMIT=0 means no limit
#  - after a "Not in scope" error, `aegle import` suggests imports ($AEGLE= to skip)
#  - each check is logged to $AGDA_CHECK_LOG; `checked` counts the modules Agda had to check
# Exit status is that of Agda (251 = heap exhausted, 124 = time limit), or 75 if --refresh gave up waiting.
AGDA=${AGDA:-$HOME/.local/opt/agda/281cb2a545/bin/agda}
NSLOTS=${NSLOTS:-4}; LEGACY=${LEGACY:-1}
DIR=${AGDA_SLOT_DIR:-/tmp/agda-slots}; LOG=${AGDA_CHECK_LOG:-$HOME/agda_research/agda-check-times.tsv}
AEGLE=${AEGLE-$HOME/agda_research/aegle/tools/aegle-local}
SELF=$(readlink -f "$0"); mkdir -p $DIR/short; mode=short
case "$1" in --bulk) mode=bulk; shift;; --refresh) mode=refresh; shift;; esac
[ $mode = bulk ] && LIMIT=${LIMIT:-1500}; LIMIT=${LIMIT:-300}
file=; for a in "$@"; do case "$a" in *.agda) file=$a;; esac; done; file=${file:-${@: -1}}
auto=
if [ -z "$MEM" ]; then
  auto=1; last=$(grep -F "	$file	" $LOG 2>/dev/null | tail -1 | grep -o 'rss_kb=[0-9]*' | cut -d= -f2)
  if [ "${last:-0}" -gt 2300000 ]; then MEM=6G; else MEM=3G; fi
fi
root=$(pwd -P); while [ "$root" != / ] && ! ls "$root"/*.agda-lib >/dev/null 2>&1; do root=$(dirname "$root"); done
[ "$root" = / ] && root=$(pwd -P)
key=$(echo "$root" | md5sum | cut -c1-12)
claim_kb=$(( ${MEM%G} * 1048576 + 524288 ))           # heap limit and 0.5 GB outside the heap
t0=$(date +%s.%N); me=$DIR/short/$(date +%s%N).$$.$key; got=
trap 'rm -f $me $DIR/rss.$$ $DIR/checked.$$ $DIR/scope.$$; [ -n "$got" ] && rm -f $DIR/claim.$got' EXIT
live_short() {                                   # waiting short checks whose tree is free; drops dead markers
  local f b t p k n=0
  for f in $(ls $DIR/short 2>/dev/null); do b=$DIR/short/$f; IFS=. read -r t p k <<< "$f"
    kill -0 "$p" 2>/dev/null || { rm -f "$b"; continue; }
    ( exec 5>$DIR/tree.$k.lock; flock -n 5 ) && n=$((n+1)); done; echo $n; }
must_wait() {                                    # as many older waiters as slots, or one waiting over 2 minutes
  local f b t p k n=0
  for f in $(ls $DIR/short 2>/dev/null | sort); do b=$DIR/short/$f; [ "$b" = "$me" ] && break
    IFS=. read -r t p k <<< "$f"; kill -0 $p 2>/dev/null || { rm -f $b; continue; }
    ( exec 5>$DIR/tree.$k.lock; flock -n 5 ) || continue
    n=$((n+1)); [ $(( ($(date +%s%N) - t) / 1000000000 )) -gt 120 ] && return 0; done
  [ $n -ge $NSLOTS ]; }
unclaimed_kb() {                                 # memory that running checks may still claim
  cat $DIR/claim.* 2>/dev/null | awk '
    NR==FNR {par[$1]=$2; rss[$1]=$3; next}
    {pid=$1; if (!(pid in par)) next; used=0
     for (q in par) {a=q; d=0; while (a in par && a!=pid && d++<8) a=par[a]; if (a==pid) used+=rss[q]}
     if ($2>used) s+=$2-used} END {print s+0}' <(ps -eo pid=,ppid=,rss=) -; }
[ $mode = short ] && : > $me                      # a waiting --refresh must not hold up the queue
lock=-s; [ $mode = refresh ] && lock=-x
while [ -z "$got" ]; do
  if [ $mode = bulk ]; then while [ "$(live_short)" != 0 ]; do sleep 5; done   # before any lock: no deadlock
  elif [ $mode = refresh ]; then
    if [ $(( $(date +%s) - ${t0%.*} )) -ge ${REFRESH_WAIT:-900} ]; then
      echo "agda-check: --refresh gave up, other checks still use the dependencies; try again later" >&2; exit 75; fi
  elif must_wait; then sleep 1; continue; fi
  exec 8>$DIR/tree.$key.lock; flock 8
  exec 4>$DIR/admit.lock; flock 4                # one admission decision at a time
  free=$(( $(awk '/MemAvailable/{print $2}' ${MEMINFO:-/proc/meminfo}) - $(unclaimed_kb) ))
  exec 6>$DIR/deps.lock
  if flock -n $lock 6 && [ $free -ge $((claim_kb + 2097152)) ] && { [ $mode != bulk ] || [ "$(live_short)" = 0 ]; }; then
    for i in $(seq 0 $((NSLOTS-1))); do
      exec 9>$DIR/slot$i.lock; flock -n 9 || continue
      if [ $i = 0 ] && [ $LEGACY = 1 ]; then exec 7>/tmp/agda-research.lock; flock -n 7 || { exec 7>&- 9>&-; continue; }; fi
      got=$i; echo "$$ $claim_kb" > $DIR/claim.$i; break
    done
  fi
  exec 4>&-
  if [ -z "$got" ]; then exec 9>&- 8>&- 6>&-; sleep 1; fi
done
rm -f $me; t1=$(date +%s.%N)
/usr/bin/time -f "%M" -o $DIR/rss.$$ timeout $LIMIT $AGDA --safe --without-K +RTS -M$MEM -A256M -RTS "$@" |
  awk -v out=$DIR/checked.$$ -v scope=$DIR/scope.$$ '{print; fflush()} /^ *Checking /{n++}
    /Not in scope:/{s=1} s{print > scope} END{print n+0 > out}'
rc=${PIPESTATUS[0]}; t2=$(date +%s.%N)
printf "%s\t%s\t%s\twait=%.1f\trun=%.1f\trss_kb=%s\tslot=%s\tmode=%s\texit=%s\tmem=%s\tchecked=%s\n" "$(date +%FT%T)" "$root" "$file" \
  "$(echo "$t1 - $t0" | bc)" "$(echo "$t2 - $t1" | bc)" "$(tail -1 $DIR/rss.$$ 2>/dev/null)" "$got" "$mode" "$rc" "$MEM" "$(cat $DIR/checked.$$)" >> $LOG
if [ $rc = 251 ] && [ -n "$auto" ] && [ $MEM = 3G ]; then
  rm -f $DIR/claim.$got $DIR/rss.$$ $DIR/checked.$$; echo "agda-check: 3 GB exhausted, repeating with 6 GB" >&2
  exec 9>&- 8>&- 7>&- 6>&-; m=; [ $mode != short ] && m=--$mode
  MEM=6G LIMIT=$LIMIT exec bash "$SELF" $m "$@"
fi
if [ -s $DIR/scope.$$ ] && [ -x "$AEGLE" ]; then
  rm -f $DIR/claim.$got; got=; exec 9>&- 8>&- 7>&- 6>&-      # the next check need not wait for this
  timeout 15 "$AEGLE" import < $DIR/scope.$$ 2>/dev/null
fi
# Queue a checked file for the search index; one background process adds the waiting files.
if [ $rc = 0 ] && [ $mode = short ] && [ -x "${AEGLE%-local}-add-later" ]; then "${AEGLE%-local}-add-later" "$file"; fi
exit $rc
