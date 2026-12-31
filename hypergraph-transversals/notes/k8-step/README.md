# Step test for D-bounds at k = 8 (and 10–12)

Companion to `papers/degree-three-seven-nine/`. Every number this code reports is computed; the meaning of each filter and how to turn the output into a proof or a counterexample is below and in `TABLES.md`.

## Setup

    python3 -m pip install ortools        # tested with ortools 9.x, Python 3.13
    cd k8-step

All scripts are plain Python. `run_step.py` uses one process per core (`--workers`, default: all cores; it uses `spawn`, because OR-Tools does not survive `fork`).

## Files

| file | role |
|---|---|
| `steplib.py` | the step test: enumerates every split of a minimal counterexample at a degree-3 vertex (paper Lemma 4.1) and applies the filters |
| `run_step.py` | parallel driver, JSON-lines output |
| `realize.py` | REAL filter: exact CP-SAT test of whether a component with m in {3,5,7} edges can carry the traces |
| `exact.py`, `split9.py` | exact minimum of D over connected structures (all of them, or those with a prescribed split) |
| `tables.py` | the conjectured tables (STRONG, FLOOR) and the proved ones (PROVED: k = 6, 7, 9) |
| `analyze_survivors.py` | turns a survivor file into a verdict: STEP CLOSES or STEP OPEN |
| `check_survivors.py` | for each remaining split type, searches for an actual hypergraph below the table (counterexample) |
| `reference/` | outputs of the runs done so far (k = 7 and k = 8, r = 0) |

## Filters (all on by default except TRIPLE)

| flag | statement | status |
|---|---|---|
| HALL | |N(U)| >= |U|+1 (Lemma 2.2(ii)) | proved, Lean `lemmaB` |
| PAIR | separated traces at C: smaller <= (D(C)+k-L(m(C)+2))/3 (Lemma 4.3, rule (T)) | proved in paper |
| LEAF | single-edge component: separated traces disjoint, any clique of pairwise separated traces totals <= k, smaller of a separated pair <= floor(k/2) | proved |
| ROWCAP | total trace at C <= D(C) | proved (a vertex x of C lies in <= 3-d_C(x) constraints) |
| THREE | exact test for 3-edge components (Lemma 5.3 generalised to all k) | exact enumeration |
| EXCH | r = 0: replacing C_i by one edge (Lemma 4.5) must not go below the table | proved in paper |
| REAL | exact realizability of the traces on a component with m <= `--real-max-m` edges (default 5; 7 is the expensive mode: 30,380 minimal covers) | computational; INFEASIBLE needs a certificate for Lean |
| TRIPLE | three-class exchange gadget | **not proved**; only with `--triple`, never for a proof |

## v2 changes

- `--cp`: CP-SAT enumerates the trace matrices (same filters, every auxiliary variable exactly determined). It gives output identical to the Python enumerator on k = 6 (r <= 1), k = 7 and k = 8 (r = 0). The full k = 6 control takes 6.5 s; it never finished before.
- Each work item is split by the traces of its first constraint, so both cores share large items. ROWCAP (total trace at C <= D(C)) prunes the enumeration.
- `realize.py`: a pairwise encoding of "no minimum transversal meets both traces", equivalent to the per-cover form (0 disagreements on 60 random queries). Set `REAL_LOG=prefix` to log every REAL removal as JSON. `REAL_LRAT=1` turns on CP-SAT's internal LRAT check, but in OR-Tools 9.15 that crashes with a fatal assertion, so it is off by default.
- `--items-from FILE` re-analyses only the splits in a survivor file (two-pass REAL for 7-edge components).
- `runs/`: logs from the 2-core run of 2026-12-29 (see the chat report).

## Commands

Controls (run these first; they reproduce the paper):

    python3 run_step.py --k 6 --table "{5:12,7:12,9:12,('r',0):12,('r',1):12,('r',2):12}" --out s6.jsonl
    python3 analyze_survivors.py s6.jsonl --k 6 --table PROVED
    # expected: r=0 items 87, survivors 5, nonleaf 0; r=1 and r=2 survivors 0; VERDICT: STEP CLOSES

    python3 run_step.py --k 7 --table "{5:13,7:14,9:15,('r',0):15,('r',1):14,('r',2):16}" --out s7.jsonl
    # expected r=0: items 152, survivors 28, nonleaf 3 -- exactly the type II configurations of Lemma 5.5
    #   (a 3-edge component with D=12 and traces (2,2,0), the other component with m = 2 mod 3, m >= 11, D_H = 13).
    # r=1 should leave only the exceptional configuration of Section 6 (m_H = 17, D_H = 13, small J touched by two
    #   constraints with traces 2,2, two 5-edge components with D = 13). analyze_survivors reports STEP OPEN for k=7
    #   because type II is closed by hand (Lemma 5.5 + Section 7), not by a filter.

The k = 8 run (the main job):

    python3 run_step.py --k 8 --table "{5:14,7:13,9:15,('r',0):15,('r',1):16,('r',2):14}" --real-max-m 7 --out s8_strong.jsonl
    python3 analyze_survivors.py s8_strong.jsonl --k 8 --table STRONG
    python3 check_survivors.py   s8_strong.jsonl --k 8 --table STRONG --tl 3600 --workers <cores>

    # weaker table, still enough for Conjecture 12:
    python3 run_step.py --k 8 --table "{5:14,7:13,9:15,('r',0):12,('r',1):13,('r',2):14}" --real-max-m 7 --out s8_floor.jsonl
    python3 analyze_survivors.py s8_floor.jsonl --k 8 --table FLOOR

Same for k = 10, 11, 12 with the tables in `tables.py` (`python3 -c "from tables import STRONG; print(STRONG[10])"`).

Timing on 2 cores: k = 8, r = 0, STRONG, `--real-max-m 5`: 68 s (505 items, 914 survivors, 845 nonleaf). With `--real-max-m 7` and r up to 3 expect hours on 2 cores; the work is split evenly over cores.

## Output format

stdout: one JSON line per r, `{"r":0,"items":505,"survivors":914,"nonleaf":845,"seconds":68}`, then `SUMMARY {...}` (also written to `<out>.summary.json` with the table, filters and rmax).

`<out>` (JSON lines), one object per surviving split:

    {"r":0, "cls_H":["r",1], "D_H":13, "iso":0,
     "comps":[[12,3],[22,7]],            # [D(C_i), class of m(C_i)]
     "sizes":[7,7,7],                    # constraint sizes after removing isolated vertices of K: P1,P2,P3, then R-edges
     "traces":[[0,2,2],[7,5,5]],         # traces[i][l] = |constraint l  meet  V(C_i)|
     "leaf":false}                       # true iff some component is a single edge

A class is an int (exact m <= 9) or `["r", j]` (every odd m >= 11 with m = j mod 3).

`check_survivors.py` prints one JSON line per split type: `{"k":8,"r":0,"comps":[7,3],"m":13,"table_m":16,"result":"FEASIBLE"|"INFEASIBLE"|"UNKNOWN","D":..,"conj12_violated":..,"seconds":..}`.
