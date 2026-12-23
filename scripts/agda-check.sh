#!/bin/bash
# Bounded concurrent Agda check.   usage: agda-check.sh [--bulk] FILE.agda [more agda args]
#  - at most $NSLOTS (default 2) Agda processes at once, each with +RTS -M$MEM (default 6G)
#  - one check per working tree at a time (interface files live next to the sources)
#  - short checks have priority; --bulk (whole-library sweeps) starts only when no short check waits
#  - waiting time and compile time are logged separately to $AGDA_CHECK_LOG
# Exit status is that of Agda (251 = heap exhausted, 124 = timeout).
AGDA=${AGDA:-$HOME/.local/opt/agda/281cb2a545/bin/agda}
NSLOTS=${NSLOTS:-2}; MEM=${MEM:-6G}; LIMIT=${LIMIT:-1500}
DIR=/tmp/agda-slots; LOG=${AGDA_CHECK_LOG:-$HOME/agda_research/agda-check-times.tsv}
mkdir -p $DIR/short; bulk=0; [ "$1" = --bulk ] && { bulk=1; shift; }
tree=$(pwd -P); key=$(echo "$tree" | md5sum | cut -c1-12)
t0=$(date +%s.%N); me=$DIR/short/$$; [ $bulk = 0 ] && : > $me
trap 'rm -f $me' EXIT
exec 8>$DIR/tree.$key.lock; flock 8                       # one check per tree
if [ $bulk = 1 ]; then while [ -n "$(ls $DIR/short 2>/dev/null)" ]; do sleep 5; done; fi
got=
while [ -z "$got" ]; do
  for i in $(seq 0 $((NSLOTS-1))); do
    exec 9>$DIR/slot$i.lock
    if flock -n 9; then got=$i; break; fi
  done
  [ -z "$got" ] && sleep 1
done
rm -f $me; t1=$(date +%s.%N)
/usr/bin/time -f "%M" -o $DIR/rss.$$ timeout $LIMIT $AGDA --safe --without-K +RTS -M$MEM -RTS "$@"
rc=$?; t2=$(date +%s.%N)
printf "%s\t%s\t%s\twait=%.1f\trun=%.1f\trss_kb=%s\tslot=%s\texit=%s\n" "$(date +%FT%T)" "$tree" "${@: -1}" \
  "$(echo "$t1 - $t0" | bc)" "$(echo "$t2 - $t1" | bc)" "$(cat $DIR/rss.$$ 2>/dev/null | tail -1)" "$got" "$rc" >> $LOG
rm -f $DIR/rss.$$; exit $rc
