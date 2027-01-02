# Sweeps for the threshold 1,245,325,849

These go with [`../paper/erdos1141-v3.tex`](../paper/erdos1141-v3.tex), a proposed revision that is kept apart from the current paper (`../paper/erdos1141.tex`, threshold 1,499,758,878). They are floating-point-free computer checks, not Lean proofs (`efcheck.py` is a floating-point sanity test).

All files are from `erdos1141-analytic-v3.zip` except `sweep.py`, copied from `../exact/` because `sweep3.py` imports it. `final_sweep.py` differs from `../exact/final_sweep.py`; the sweeps here use only its `J1` table.

They need `sympy` (`efcheck.py` also needs `numpy`). Run from this folder:

```sh
python3 sweepC.py 0 2    # lower half of the intervals
python3 sweepD.py 0 2    # upper half, part 1
python3 sweepD.py 1 2    # upper half, part 2
```

`sweepB_result.txt` holds those three result lines as delivered in the archive: 8050 intervals, 913 failures, the last ending at 1,245,325,849. They were not rerun when this folder was committed.
