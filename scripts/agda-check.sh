#!/bin/bash
# Bounded concurrent Agda check.   usage: agda-check.sh [--bulk|--refresh] FILE.agda [more agda args]
#                                         agda-check.sh --warm WORKTREE   copy checked interfaces from develop
#  - at most $NSLOTS checks at once (default: the number in $AGDA_SLOT_DIR/slots, or 4), one per working tree (nearest parent with a .agda-lib)
#  - heap limit $MEM: by default 3G, or 6G if the last check of FILE used more than 2.2 GB; a check that
#    exhausts the automatic 3G is repeated once with 6G. If the log shows that FILE, or the dependency at which the
#    memory ran out, passed only with more than 6G, the automatic limit is that value
#  - a check starts only if free memory, less what running checks may still claim, covers its claim + 2 GB. The claim
#    is MEM + 0.5 GB, or 1.2 times the largest use in the last 3 checks of FILE + 0.5 GB if that is less
#  - after 60 s, and then every 2 minutes, a line on stderr says what Agda is checking
#  - a module that takes more than $MODULE_LIMIT seconds (default 60) stops the check: exit 77, TOO SLOW. A file that
#    or dependency that passed before may take 1.5 times its last time. Not applied to --bulk, --refresh and LIMIT=0
#  - exit 76, nothing checked: FILE ran out of the same memory before and no source of the library changed since.
#    FORCE=1 checks it anyway; a larger MEM is always allowed
#  - short checks go first come, first served; --bulk (whole-library sweeps) starts only when none
#    could start instead
#  - checks share the dependency lock; --refresh (rebuild stale shared dependencies) holds it alone. A check
#    that cannot get this lock gives its slot back. --refresh gives up after $REFRESH_WAIT seconds (default 900)
#  - slot 0 also takes the legacy /tmp/agda-research.lock ($LEGACY=0 to skip)
#  - $LIMIT seconds stop the whole check, dependencies included (default 900, --bulk 1500); LIMIT=0 means no limit
#  - after a "Not in scope" error, `aegle import` suggests imports ($AEGLE= to skip)
#  - after exit 77 or 251, agda-slow names the slow definition ($SLOW_LIMIT seconds, default 30; 0 to skip)
#  - the last line on stderr is EXIT=n
#  - warnings about other libraries are left out; after an error a last line names the line and definition of the
#    first one, unsolved metas last
#  - the modules checked are queued for the search index ($AEGLE= to skip)
#  - for a FILE in examples/agda, that directory is on the include path; other files cannot import examples. Examples
#    are not queued for the index
#  - each check is logged to $AGDA_CHECK_LOG; `checked` counts the modules Agda had to check
#  - if agda-server is ready, it does the short checks with the automatic 3G: its loaded modules are shared. It is
#    not used on develop, with LIMIT=0 or a given $AGDA, or with AGDA_SERVER= (empty). Without a server, Agda runs as
#    usual. The log then says server=1, and rss_kb is the memory that only this check used
# Exit status is that of Agda (251 = heap exhausted, 124 = time limit), or 75 if --refresh gave up waiting.
AGDA_SERVER=${AGDA_SERVER-$HOME/.local/bin/agda-server}; [ -n "$AGDA" ] && AGDA_SERVER=
AGDA=${AGDA:-$HOME/.local/opt/agda/281cb2a545/bin/agda}
LEGACY=${LEGACY:-1}
DIR=${AGDA_SLOT_DIR:-/tmp/agda-slots}; NSLOTS=${NSLOTS:-$(cat $DIR/slots 2>/dev/null || echo 4)}; LOG=${AGDA_CHECK_LOG:-$HOME/agda_research/agda-check-times.tsv}
AEGLE=${AEGLE-$HOME/agda_research/aegle/tools/aegle-local}
SELF=$(readlink -f "$0"); mkdir -p $DIR/short; mode=short
case "$1" in --warm) exec python3 "$(dirname "$SELF")/agda-warm.py" "${2:?worktree}" "${WARM_FROM:-$HOME/agda_research/atg-sq-integrate}";; esac
case "$1" in --bulk) mode=bulk; shift;; --refresh) mode=refresh; shift;; esac
[ $mode = bulk ] && LIMIT=${LIMIT:-1500}; LIMIT=${LIMIT:-900}
file=; for a in "$@"; do case "$a" in *.agda) file=$a;; esac; done; file=${file:-${@: -1}}
# The log entry of the last check in any tree that passed and in which PATH was the only module checked.
passed() { grep -E "	([^	]*/)?$1	.*	exit=0	.*	checked=1\$" $LOG 2>/dev/null | tail -1; }
path() { local m; m=$(cat $DIR/now.$$ 2>/dev/null); echo "${m//.//}.agda"; }      # the module being checked, A.B as A/B.agda
needs() { passed "$1" | tr '\t' '\n' | awk -F= '$1=="rss_kb"{r=$2} $1=="mem"{m=$2+0} END{print (r>4000000 && m>6) ? m : 0}'; }
auto=
if [ -z "$MEM" ]; then
  auto=1; last=$(grep -F "	$file	" $LOG 2>/dev/null | grep -v "	server=1	" | tail -1 | grep -o 'rss_kb=[0-9]*' | cut -d= -f2)
  if [ "${last:-0}" -gt 2300000 ]; then MEM=6G; else MEM=3G; fi
  n=$(needs "${file#src/}"); [ "$n" -gt 6 ] && MEM=${n}G
fi
root=$(pwd -P); while [ "$root" != / ] && ! ls "$root"/*.agda-lib >/dev/null 2>&1; do root=$(dirname "$root"); done
[ "$root" = / ] && root=$(pwd -P)
examples=(); case "$(realpath -m "$file")" in "$(realpath "$root")"/examples/agda/*) examples=(-i "$root/examples/agda");; esac
key=$(echo "$root" | md5sum | cut -c1-12)
oom=$DIR/oom.$(echo "$root/${file#"$root"/}" | md5sum | cut -c1-16)      # heap limit of the last check that exhausted it
if [ -s "$oom" ] && [ -z "$FORCE" ] && [ "$(cat $oom)" -ge "${MEM%G}" ] &&
   [ -z "$(find "$root" -name '*.agda' -newer $oom -not -path '*/_build/*' -print -quit)" ]; then
  echo "agda-check: NOT CHECKED (exit 76). $file ran out of $(cat $oom) GB before, and no source changed since. Change it, set a larger MEM, or use FORCE=1." >&2
  exit 76
fi
server=; kind=-v                                      # memory of server checks is recorded apart
if [ -x "$AGDA_SERVER" ] && [ -n "$auto" ] && [ $MEM = 3G ] && [ $mode = short ] && [ "$LIMIT" != 0 ] &&
   [ "$(git -C "$root" branch --show-current 2>/dev/null)" != develop ] && "$AGDA_SERVER" status >/dev/null 2>&1; then
  server="$AGDA_SERVER check --report $DIR/private.$$ --or"; kind=-e; fi
claim_kb=$(( ${MEM%G} * 1048576 + 524288 ))           # heap limit and 0.5 GB outside the heap
past=$(grep -F "	$file	" $LOG 2>/dev/null | grep $kind "	server=1	" | tail -3 | grep -o 'rss_kb=[0-9]*' | cut -d= -f2 | sort -n | tail -1)
[ "${past:-0}" -gt 0 ] && [ $((past * 6 / 5 + 524288)) -lt $claim_kb ] && claim_kb=$((past * 6 / 5 + 524288))
t0=$(date +%s.%N); me=$DIR/short/$(date +%s%N).$$.$key; got=
trap 'rm -f $me $DIR/rss.$$ $DIR/checked.$$ $DIR/scope.$$ $DIR/now.$$ $DIR/at.$$ $DIR/pid.$$ $DIR/slow.$$ $DIR/start.$$ $DIR/files.$$ $DIR/private.$$; [ -n "$got" ] && rm -f $DIR/claim.$got' EXIT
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
position() { echo "$(cat $DIR/now.$$ 2>/dev/null)$(sed 's/^/, /' $DIR/at.$$ 2>/dev/null)"; }
if [ $mode != short ] || [ $LIMIT = 0 ]; then MODULE_LIMIT=0; elif [ -z "$MODULE_LIMIT" ]; then
  MODULE_LIMIT=$(grep -F "	$file	" $LOG 2>/dev/null | grep "	exit=0	.*	checked=1" | tail -1 | grep -o 'run=[0-9]*' | awk -F= '{t=$2*1.5} END{print (t>60) ? int(t) : 60}'); fi
: > $DIR/now.$$; stamp=$DIR/start.$$; : > $stamp
( exec 4>&- 6>&- 7>&- 8>&- 9>&-; SECONDS=0; next=${NOTE_AFTER:-60}          # must not hold the locks
  while sleep 2 && [ -e $DIR/now.$$ ]; do
    [ $MODULE_LIMIT != 0 ] && [ $(( $(date +%s) - $(stat -c %Y $DIR/now.$$ 2>/dev/null || date +%s) )) -ge $MODULE_LIMIT ] &&
      [ $(( $(date +%s) - $(stat -c %Y $DIR/now.$$ 2>/dev/null || date +%s) )) -ge \
        "$(passed "$(path)" | grep -o 'run=[0-9]*' | awk -F= '{t=int($2*1.5)} END{print t+0}')" ] &&
      : > $DIR/slow.$$ && kill $(cat $DIR/pid.$$) 2>/dev/null && break
    [ $SECONDS -ge $next ] && { echo "agda-check: ${SECONDS} s, checking $(position)" >&2; next=$((next + 120)); }; done ) &
export AGDA_PROGRESS=$DIR/at.$$
/usr/bin/time -f "%M" -o $DIR/rss.$$ timeout $LIMIT sh -c 'echo $$ > "$0"; exec "$@"' $DIR/pid.$$ $server $AGDA --safe --without-K --trace-imports=2 +RTS -M$MEM -A256M -RTS "${examples[@]}" "$@" |
  awk -v out=$DIR/checked.$$ -v scope=$DIR/scope.$$ -v now=$DIR/now.$$ -v files=$DIR/files.$$ -v errors=$DIR/errors.$$ -v root="$root/" '/^ *Finished [^ ]*\.$/{if (d>0) d--; if (d>0) {print m[d] > now; close(now)} next}    # back to the importer
    /^$|^\/[^ ]*:[0-9]+[.,][0-9]|^ *Checking /{skip=(/: warning: -W/ && index($0, root)!=1)}      # warnings about other libraries
    !skip{print; fflush()} /: error: \[/ && index($0, root)==1{print > errors; fflush(errors)} /^ *Checking /{n++; m[++d]=$2;
    f=$0; sub(/^[^(]*\(/, "", f); sub(/\)[^)]*$/, "", f); if (index(f, root)==1) {print f > files; fflush(files)} print $2 > now; close(now)}
    /Not in scope:/{s=1} s{print > scope} END{print n+0 > out}'
rc=${PIPESTATUS[0]}; by=; [ -s $DIR/private.$$ ] && { by="	server=1"; mv $DIR/private.$$ $DIR/rss.$$; }; t2=$(date +%s.%N); at=
[ -e $DIR/slow.$$ ] && [ $rc != 0 ] && rc=77
more=0; [ $rc = 251 ] && [ -n "$auto" ] && { more=$(needs "$(path)"); [ $MEM = 3G ] && [ $more = 0 ] && more=6; }
case $rc in 251|124|143|77) at="	at=$(position)"; echo "agda-check: stopped (exit $rc) while checking $(position)" >&2;; esac
# Name the definition of the first error; an unsolved meta is often only a consequence of another error.
first=$( { grep -v '\[Unsolved' $DIR/errors.$$; cat $DIR/errors.$$; } 2>/dev/null | head -1); rm -f $DIR/errors.$$
if [ -n "$first" ]; then src=${first%%:*}; line=${first#*:}; line=${line%%[.,]*}
  awk -v at="$line" -v kind="${first##*error: }" 'function word(s){sub(/^ */, "", s); sub(/[ ({].*/, "", s); return s}
    NR>at{exit} {text=$0} /^ *[^ ({].* : |^ *[^ ({]+ :$/ && !/^ *(--|→|let |in |where|with |rewrite|field)/{name=word($0); from=NR}
    END{sub(/^ */, "", text); printf "agda-check: first error %s, line %d%s: %s\n", kind, at, name ? ", after the signature of " name " (line " from ")" : "", substr(text, 1, 160)}' "$src" >&2
fi
# Large literals in types are a frequent cause (SLOWNESS.md, 25 December 2026).
case $rc in 251|124|77) lit=$(sed 's/--.*//' "$(grep -F "/$(path)" $DIR/files.$$ 2>/dev/null | tail -1)" 2>/dev/null | grep -nowE '[0-9]{5,}' | head -3 | tr '\n' ' ')
  [ -n "$lit" ] && echo "agda-check: large literals at line:number $lit- Agda may unfold them in unary. Prove the lemma with the constants as variables and apply it at the literals in one last step; see \"Large literals\" in ~/agda_research/SLOWNESS.md" >&2;;
esac
if [ $rc = 77 ]; then
  echo "agda-check: TOO SLOW (exit 77), not checked: more than $MODULE_LIMIT s for one module. Make it faster (~/agda_research/SLOWNESS.md) or split it; MODULE_LIMIT=N allows more once." >&2
  echo "agda-check: most frequent cause: a lemma proved at a concrete field or size (Rad, K₁₀) instead of for every structure; then \`with\` over a computed term, and \`_\` for a large structure" >&2
  grep -nE '(^|[[:space:]])(rewrite|with)[[:space:]]|\bRad\b' "$file" | head -5 | cut -c1-140 >&2
elif [ $rc = 0 ] && [ "$(cat $DIR/checked.$$)" = 1 ] && [ $(echo "$t2 - $t1 > 30" | bc) = 1 ]; then
  echo "agda-check: passed, but slow ($(echo "$t2 - $t1" | bc | cut -d. -f1) s; the aim is 30 s). Please note it in SLOWNESS.md or make it faster." >&2
fi
# Name the slow definition: agda-slow asks Agda for its position, which an ordinary run does not print.
slow="$(dirname "$AEGLE")/agda-slow"; stuck=$(grep -F "/$(path)" $DIR/files.$$ 2>/dev/null | tail -1)
case $rc in 251|77) if [ "$more" -le "${MEM%G}" ] && [ "${SLOW_LIMIT:=30}" != 0 ] && [ -n "$stuck" ] && [ -x "$slow" ]; then
  echo "agda-check: looking for the slow definition, at most $SLOW_LIMIT s (SLOW_LIMIT=0 to skip)" >&2
  (cd "$root" && MEM=$MEM AGDA=$AGDA timeout $((SLOW_LIMIT + 15)) "$slow" --limit $SLOW_LIMIT "$stuck" 4>&- 2>&1) >&2; fi;; esac
printf "%s\t%s\t%s\twait=%.1f\trun=%.1f\trss_kb=%s\tslot=%s\tmode=%s\texit=%s\tmem=%s%s\tchecked=%s%s\n" "$(date +%FT%T)" "$root" "$file" \
  "$(echo "$t1 - $t0" | bc)" "$(echo "$t2 - $t1" | bc)" "$(tail -1 $DIR/rss.$$ 2>/dev/null)" "$got" "$mode" "$rc" "$MEM" "$by" "$(cat $DIR/checked.$$)" "$at" >> $LOG
if [ $rc = 251 ] && [ "$(cat $DIR/checked.$$)" -le 1 ]; then echo "${MEM%G}" > $stamp; mv $stamp $oom; touch -d "@$t1" $oom
elif [ $rc = 0 ]; then rm -f $oom; fi; rm -f $stamp $DIR/now.$$ $DIR/at.$$ $DIR/pid.$$ $DIR/slow.$$
if [ "$more" -gt "${MEM%G}" ]; then
  rm -f $DIR/claim.$got $DIR/rss.$$ $DIR/checked.$$; echo "agda-check: ${MEM%G} GB exhausted, repeating with $more GB; modules already checked are kept" >&2
  exec 9>&- 8>&- 7>&- 6>&-; m=; [ $mode != short ] && m=--$mode
  MEM=${more}G LIMIT=$LIMIT exec bash "$SELF" $m "$@"
fi
if [ -s $DIR/scope.$$ ] && [ -x "$AEGLE" ]; then
  rm -f $DIR/claim.$got; got=; exec 9>&- 8>&- 7>&- 6>&-      # the next check need not wait for this
  timeout 15 "$AEGLE" import < $DIR/scope.$$ 2>/dev/null
fi
# Queue FILE and every module of the library that Agda checked on the way for the search index; one background process
# adds them and leaves out modules whose check did not finish.
if [ -x "${AEGLE%-local}-add-later" ]; then
  { [ $rc = 0 ] && echo "$file"; cat $DIR/files.$$ 2>/dev/null; } | grep -v '^\(.*/\)\?examples/' | sort -u | "${AEGLE%-local}-add-later" -; fi
echo "EXIT=$rc" >&2; exit $rc
