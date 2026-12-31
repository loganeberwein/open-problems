#!/bin/bash
# Theorem G': about 8 minutes on 2 cores
cd "$(dirname "$0")"; g++ -O3 -march=native -fopenmp pricecheck_sides.cpp -o pcs || exit 1
for g in "S1 .003" "S2 .012"; do set -- $g; python3 togrid.py $1.json > /tmp/$1.txt; P=$(python3 -c "import json;print(*json.load(open('$1.json'))['prices'])"); echo "== $1 tolerance $2"; ./pcs /tmp/$1.txt $2 .02 4.7072 3 4 $P; done
python3 eliminate_sides.py .003 .012
