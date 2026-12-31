#!/bin/bash
# About 10 minutes on 2 cores.
set -e; cd "$(dirname "$0")"; B=$(mktemp -d); g++ -O3 -march=native -fopenmp -o $B/pc pricecheck.cpp
for g in "G1 .0028" "G2 .0045" "G3 .0028"; do set -- $g; echo "== $1, tolerance $2"
 P=$(python3 -c "import json;d=json.load(open('$1.json'));print({4:2,8:3}[d['q']],d['k'],*d['prices'])"); python3 togrid.py $1.json > $B/$1.txt; $B/pc $B/$1.txt $2 .02 2 $P; done
python3 eliminate.py .0028 .0045 .0028; rm -rf $B
