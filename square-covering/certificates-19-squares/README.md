# Theorem G: covers by 19 unit squares

`./run_all.sh` (about 5 minutes on 2 cores) proves the class-dependent bounds of three measures on [0,4]² in integer arithmetic (`pricecheck.cpp`) and checks which class counts survive (`eliminate.py`): only 4 corner squares with 8 + 7 or 9 + 6. See Section G of `square-covering-notes-v6.md`.

`cover_search.cpp` is the search program for actual covers (floating point).

`./run_sides.sh` (about 8 minutes) proves Theorem G′ from `S1.json`, `S2.json` with one price per side (`pricecheck_sides.cpp`, `eliminate_sides.py`). `lp_sides.py` with `lp_mass.cpp` (compiled to `bande.so`) is the linear program that found them. `ring_search.cpp`: covers started from a ring of 12 (`RING=1 THR=3.985 ./ring_search 19 4.03 1 1 400 7`).

`side_waste.cpp`: least waste near one side (random starts; the side conjecture it was written for is false): `./side_waste L innerSquares seconds seed mu`.

`lattice_ce.py`, `shared_ce.py`: two families of exact counterexamples to the side conjecture (rational arithmetic; `python3 lattice_ce.py`, `python3 shared_ce.py`).
