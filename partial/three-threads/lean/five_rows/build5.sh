#!/bin/bash
# usage: LEAN=/path/to/lean-4.36.0/bin/lean ./build5.sh [jobs]    (needs PolyCheck.lean in the same directory)
LEAN=${LEAN:-lean}; export LEAN LEAN_PATH=.
for f in PolyCheck PolyCheck5; do [ -f $f.olean ] || $LEAN -o $f.olean $f.lean || exit 1; done
one(){ s=$(date +%s); $LEAN $1 > /tmp/$1.out 2>&1; echo "$1 exit $? theorems $(grep -c '^theorem' $1) errors $(grep -c error /tmp/$1.out) sorry $(grep -c 'uses .sorry' /tmp/$1.out) $(( $(date +%s)-s )) s"; }
export -f one; ls FiveRow*.lean | xargs -P ${1:-2} -I{} bash -c 'one {}' | sort
echo 'import PolyCheck5
#print axioms PolyCheck.Cell5.sound' > /tmp/Ax5.lean; $LEAN /tmp/Ax5.lean
