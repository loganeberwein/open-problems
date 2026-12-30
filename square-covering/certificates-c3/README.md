# S(k² + 3) = k for k ≥ 5, and S(12) > 3

`./run_all.sh` runs every check (about 10 minutes on 2 cores). The proof is Section F of `square-covering-notes-v3.md`.

* `measure.json`: the measure for all k ≥ 10. `measure_k5.json` … `measure_k9.json`: the measures for k = 5 to 9.
* `side_small_tilts.py`, `side_check.cpp`: Lemma F1, all tilts. `side_slabs.txt`: the slabs used.
* `gridcheck.cpp`: Lemma F2 and the five finite cases. `togrid.py` writes its input.
* `cover12.json`, `cover12.py`: 12 unit squares covering side 3.007.
* `independent_search.py`, `band.cpp`: separate floating-point check. `negative_control.py`: a measure that must be rejected.
