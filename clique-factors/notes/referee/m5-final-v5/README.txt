Final referee checks for BKT(r,5), author's code at commit a0fb9ec.

From the definition only (no author's module, no lemma):
  ind.py R            Rooted_5(R,5), all 88 placements, every clause added at once (R = 2, 3).
  ind4.py R X MODE T W [placements]   the same with clauses added on demand (gcc -O3 -shared -fPIC -o fc.so fc.c first).
                      X = amount by which the high caps are raised (control), T = seconds per placement, W = processes.
                      MODE plain: nothing else.  MODE n01: |Z| least and most edges.
  ind5acc.py          the same with "all three classes are accessible, in the order 1,2,3" (mode acc). Used for a = 3, r = 5, 6.
Needs the author's folders (copy p_accept.py, n_accept.py next to search/v8, ta11v.py next to search/v9, m6s.py next to search/v8):
  p_accept.py M R SEED T   genuine extremal counterexamples with raised caps, put vertex by vertex into pat.build.
  ta11v.py            ta11.py with the corrected line 3*(one1-NE-bo)+mg >= sum(gm[c]).
  m6s.py              200 of the 2,061 patterns for m = 6, solved again with both checkers.
logs/                 output of the runs. ind5.log was stopped on purpose after the placements with >= 3 high vertices in X_0 (and some more); it is not a complete r = 5 run.
