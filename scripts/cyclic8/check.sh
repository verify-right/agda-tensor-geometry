#!/bin/bash
# usage: check.sh Module.Path  -> exit status of agda, output in /tmp/cs8_<mod>.out
f=$1; o=/tmp/cs8_$(basename $f .agda).out
cd /home/piter/agda_research/atg-r1-rational-certificates
timeout 1500 flock /tmp/agda-research.lock ~/.local/opt/agda/281cb2a545/bin/agda --safe --without-K +RTS -M8G -RTS $f > $o 2>&1
echo "exit $?" >> $o; grep -v "Shadowing\|SymClosure\|when scope checking the decl\|^$\|Closure/Symmetric" $o | tail -${2:-30}
