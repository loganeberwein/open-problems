#!/bin/bash
# Reproduces every log in ../logs. Needs g++, python3, python-flint, sympy, numpy, scipy.
L=../logs; mkdir -p $L
r(){ n=$1; shift; { echo "\$ $*"; s=$(date +%s); "$@" 2>&1; echo "[exit $?, $(( $(date +%s)-s )) s]"; } > $L/$n.log; echo "$n done"; }
for f in drift mono run back local orb; do g++ -O3 -march=native -std=c++17 $f.cpp -o $f 2>/dev/null; done
# Section 1
r 1_local_322 ./local 1 20 3 2 2;  r 1_local_422 ./local 1 20 4 2 2;  r 1_local_533 ./local 1 20 5 3 3;  r 1_local_53 ./local 1 20 5 3
r 1_mono_311 ./mono 7 8 5 19 3 1 1;  r 1_mono_422 ./mono 7 8 8 28 4 2 2;  r 1_mono_321 ./mono 7 8 6 22 3 2 1
r 1_drift_221 ./drift 1 60000 6 24 2 2 1;  r 1_drift_321 ./drift 1 60000 6 24 3 2 1;  r 1_drift_322 ./drift 1 60000 6 24 3 2 2
r 1_identity_221 ./orb 7 300 5 2 2 1;  r 1_identity_321 ./orb 7 300 5 3 2 1
r 1_backward_221 ./run 1 50 14 2 2 1;  r 1_retreat_221 ./back 1 80 12 2 2 1;  r 1_retreat_331 ./back 1 80 12 3 3 1
# Section 2
r 2_sign_tests python3 sep_verify.py;  r 2_constants python3 const2.py;  r 2_all_pairs python3 lc.py 60;  r 2_margins python3 marg.py
# Section 3
r 3_three_row_verify python3 three_row_verify.py 40;  r 3_coefficients python3 chain.py;  r 3_generate_lean python3 genlean3.py
r 3_box_lemma python3 box2.py lemma;  r 3_box_3rows python3 box2.py 3 14 1;  r 3_box_4rows python3 box2.py 4 7 1;  r 3_box_5rows python3 box2.py 5 6 1
r 3_box_4rows_random python3 r4.py 4 1 200;  r 3_box_4rows_large python3 r4grid.py;  r 3_failed_criterion python3 nd2.py
r 3_four_row_one_verify python3 four_verify.py 30;  r 3_four_row_one_lean python3 mk4.py;  r 3_lowest_box python3 r4small.py
r 3_four_row_one_supports timeout 540 python3 scr4.py
r 3_four_row_two_verify python3 four2_verify.py 30;  r 3_four_row_general_verify python3 four_general_verify.py 16;  r 3_four_row_general_cells python3 region2.py
# Section 4
r 4_rank3_rayleigh_steps python3 ray3_steps.py;  r 4_rank3_rayleigh_search python3 ray3.py 200
r 4_theorem_tests python3 lemT.py 1 90;  r 4_S8 python3 s8_final.py;  r 4_rayleigh_ratio python3 ray.py
r 4_general_matroids python3 gen.py 1 150;  r 4_sampled_matroids python3 mat.py 1 90;  r 4_rank2 python3 rk2.py;  r 4_two_column_search python3 cx.py 50 1 40
