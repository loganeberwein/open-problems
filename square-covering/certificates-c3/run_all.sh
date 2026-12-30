#!/bin/bash
# g++ with OpenMP, python3 with python-flint and numpy. About 10 minutes on 2 cores.
set -e; cd "$(dirname "$0")"; B=$(mktemp -d)
g++ -O3 -march=native -fopenmp -o $B/side side_check.cpp; g++ -O3 -march=native -fopenmp -o $B/grid gridcheck.cpp
g++ -O3 -march=native -ffast-math -shared -fPIC -o band.so band.cpp
echo "== side, tan(th/2) <= 1/50"; python3 side_small_tilts.py 1/50
echo "== side, larger tilts"; python3 -c "import json;d=json.load(open('measure.json'));print(d['W']);[print(*d[k]) for k in('lam','al','bn','bf')]" > $B/s.txt; $B/side $B/s.txt 0.02 12 side_slabs.txt
echo "== corner <= 1+1/400"; python3 togrid.py measure.json > $B/c.txt; $B/grid $B/c.txt .0025 .02 4.7072
for a in "5 .0036 2.5" "6 .0095 3" "7 .0118 3.5" "8 .012 4" "9 .0118 4.5"; do set -- $a; echo "== k=$1"; python3 -c "
import json;from fractions import Fraction as F
d=json.load(open('measure_k$1.json'));k=d['k'];W=d['W'];t=F(sum(map(sum,d['cell'])),16*W)+F(sum(map(sum,d['H']))+sum(map(sum,d['V'])),4*W);assert t>(k*k+3)*(1+F('$2'));print('total',float(t),'> (k^2+3)(1+eps) =',float((k*k+3)*(1+F('$2'))))"
python3 togrid.py measure_k$1.json > $B/f.txt; $B/grid $B/f.txt $2 .02 $3; done
echo "== independent search"; python3 independent_search.py x
echo "== 12 squares cover side 3.007"; python3 cover12.py
echo "== negative control (must say NOT PROVED)"; python3 negative_control.py; python3 togrid.py /tmp/bad.json > $B/b.txt; $B/grid $B/b.txt .0025 .02 4.7072 | tail -1 || true
rm -rf $B band.so __pycache__
