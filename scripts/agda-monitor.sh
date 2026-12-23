#!/bin/bash
# Aggregate RSS of running Agda processes, slot occupancy, queued short checks, memory headroom.
ps -C agda -o pid=,rss=,etimes=,args= | awk '{s+=$2; printf "agda pid=%s rss=%.1fGB up=%ss\n",$1,$2/1048576,$3} END{printf "aggregate agda RSS: %.1f GB\n", s/1048576}'
echo "queued short checks: $(ls /tmp/agda-slots/short 2>/dev/null | wc -l)"
free -g | awk 'NR==2{print "memory: used "$3" GB, available "$7" GB of "$2" GB"}'
tail -3 ${AGDA_CHECK_LOG:-$HOME/agda_research/agda-check-times.tsv} 2>/dev/null
