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
r 3_four_rows_all python3 four_all_verify.py 18;  r 3_four_rows_missed_bases python3 near.py 5;  r 3_limit_shapes python3 lim.py;  r 3_limit_interior_point python3 limp.py;  r 3_limit_more_rows python3 limr.py
r 3_four_rows_cells python3 chreg2.py
# Section 4
r 4_rank3_boards_seed3 python3 cd3y.py 3 500;  r 4_rank3_boards_seed4 python3 cd3y.py 4 500
r 4_rank3_rayleigh_steps python3 ray3_steps.py;  r 4_rank3_rayleigh_search python3 ray3.py 200
r 4_theorem_tests python3 lemT.py 1 90;  r 4_S8 python3 s8_final.py;  r 4_rayleigh_ratio python3 ray.py
r 4_general_matroids python3 gen.py 1 150;  r 4_sampled_matroids python3 mat.py 1 90;  r 4_rank2 python3 rk2.py;  r 4_two_column_search python3 cx.py 50 1 40

# Section 3, five rows
cd five_rows; L=../../logs
r 3_five_replay python3 replay5.py 2;  r 3_five_check python3 check5.py 8 five-row-cells.json;  r 3_five_onerow python3 onerow.py;  r 3_five_open_sample python3 open_sample.py
r 3_five_limit_one_point python3 lim5.py;  r 3_five_limit_interval python3 int5.py;  r 3_five_limit_two_points python3 two5.py
r 3_five_open_share python3 open_share.py five-row-cells.json 200
# Section 3, all rows
cd ../all_rows
r 3_all_uniform python3 uniform_check.py; r 3_all_misc python3 misc_check.py; r 3_all_corner_21 python3 corner_all.py 21; r 3_all_qpairs python3 qpairs.py 15; r 3_all_skew python3 skew.py 50
r 3_all_window6 python3 vwin.py c6.json; r 3_all_window7 python3 vwin.py c7.json; r 3_all_corner_random python3 hp.py 1 480
# Section 3.11, 3.12: two corners, orders of corners
r 3_two_hook_formula python3 hooks.py; r 3_two_relations python3 check_two_hook.py; r 3_two_rows_symbolic python3 tworow.py; r 3_two_hooks_symbolic python3 hooksign.py
r 3_two_compatible python3 kab.py 44; r 3_two_position python3 orient.py; r 3_posets python3 posets.py
r 3_corner_compat python3 compat.py 21; r 3_corner_order_all python3 order.py 17; r 3_corner_order3 python3 order3.py 20; r 3_corner_someorder python3 someorder.py; r 3_corner_monotone python3 mono.py 19 150
# Section 3.13 to 3.15: three rows with two corners, orders of the corners, families
r 3_three_alphas python3 alphas.py; r 3_three_symbolic python3 sym8.py; r 3_three_check python3 check_identities.py 44; r 3_three_row2 python3 row2.py 60; r 3_three_quadratic python3 quad.py
r 3_three_extremes python3 abbtest.py; r 3_three_open_gap python3 hold2.py; r 3_three_open_search python3 hold3.py; r 3_three_pointwise python3 fib4.py 36; r 3_families python3 families.py
r 3_order_staircases python3 stair.py; r 3_order_rules python3 rules.py 21; r 3_order_rules2 python3 rules2.py; r 3_order_first_failures python3 firstfail.py; r 3_order_three_corners python3 mono3.py 32
# Section 3.13 (row 2), 3.14 near-rectangles with any number of rows, 3.15 least-gap rule
r 3_near_row2_uniform python3 check_row2.py; r 3_near_row2_symbolic python3 sym9.py; r 3_near_row2_cone python3 zero.py; r 3_near_ratios python3 look.py; r 3_near_recursions python3 recur.py; r 3_near_rowK python3 rowKproof.py
r 3_near_rowK_coefficients python3 lookK.py; r 3_near_rowK_lp python3 lpK.py; r 3_near_last_corner python3 delta2.py
r 3_order_least_gap python3 spread2.py 27 24 21; r 3_order_gap_exact python3 gapexact.py 24 20 18; r 3_order_least_gap_random python3 spread3.py
