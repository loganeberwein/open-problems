#!/bin/bash
# usage: LEAN=/path/to/lean ./check_all.sh NMIN NMAX [jobs]    (appends to kernel_check.log)
LEAN=${LEAN:-lean}; [ -f SignCert.olean ] || $LEAN -o SignCert.olean SignCert.lean
one(){ s=$(date +%s); if LEAN_PATH=. $LEAN $1 > /tmp/$$.$(basename $1).out 2>&1 && ! [ -s /tmp/$$.$(basename $1).out ]; then r=ok; else r=FAIL; fi; echo "$(basename $1 .lean) $r $(( $(date +%s)-s ))s" >> kernel_check.log; }
export -f one; export LEAN
for n in $(seq $1 $2); do printf 'Cert/N%03d.lean\n' $n; done | xargs -P ${3:-2} -I{} bash -c 'one {}'
