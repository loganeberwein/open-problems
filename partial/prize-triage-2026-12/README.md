# Cash-prize triage, December 2026

Two passes over the 56 cash-prize problems listed on [Left to Solve](https://lefttosolve.com/prizes) (5 Clay problems, Beal, Collatz and 49 Erdős prizes), run 2026-12-08. Nothing here solves any problem. The point is to record which prizes are reachable and what was checked, so nobody repeats it.

Labels follow the repository convention: [Proved], [Reduction], [Computed], [Heuristic], [Conjecture].

## Pass 1: barrier map of all 56 (one Sonnet subagent each)

Each subagent ran for a few minutes, many read stored page copies, and the erdosproblems.com forum threads were blocked. No subagent built a fake model, so every barrier label is provisional. This is triage, not certification. The prizes page lists 56 problems while the homepage says 64; the missing 8 were not chased.

**Tier A: verification or finite work**
- **Erdős 114 ($250).** Tao proved it for large n; Zhang (arXiv 2611.12830, Nov 2026) claims the full result, using interval arithmetic for 9 ≤ n < 256. The remaining task is auditing those certificates. [Heuristic: cleanest target]
- **Erdős 19 ($500, Erdős–Faber–Lovász).** Proved for large n (Kang–Kelly–Kühn–Methuku–Osthus, Annals 2023) with no explicit threshold N₀; the finite range is not concrete.
- **Erdős 634 ($25).** The prime case is reportedly done and Lean-checked (Beeson–Rosu); composite n is open.
- **Erdős 32 ($50).** A preprint (arXiv 2610.14127) claims a lower bound ruling out the O(log N) version; unverified.
- **Erdős 107 ($500, Erdős–Szekeres).** Upper-bound improvements exist; the prize needs the exact value.
- **Erdős 99 ($100/$50).** Minimum-diameter point sets; see pass 2 for why computation cannot settle it.

**Tier B: needs a new idea, live partial progress.** Erdős 165, 128, 64, 20, 30, 500, 52, 161(i), 564, 592, 1191(i), 39, 41, 28, 40, 66, 687(i), 78, 86, 104, 120, 241, 1029, 159, 132, 708, 552(i), 101/588 (the same problem at k = 4), 89, 661, 50, 647, 7, 1052, 470(i), 595, 601 (likely independent of ZFC), 713(i), and Navier–Stokes (the claimed blow-up needs forcing, so it is not the unforced Clay problem).

**Tier C: out of reach.** P vs NP, BSD, Yang–Mills, Hodge, Beal, Collatz, Erdős 142 ($10,000), 77, 1135 (Collatz again), 712.

**Correction.** The pass-1 summary said Erdős 64 had "SAT checks up to 40 vertices". That is wrong: the verified bound is 23 vertices (arXiv 2609.04686; see `reports/64.md`).

## Pass 2: settle-by-computation checks (Sonnet subagents, 2 cores each)

Each problem tagged in pass 1 as possibly finite was checked against the site's own label and, where useful, a short computation was run. Full reports are in `reports/`; code is in `code/`.

| Problem | Prize | Verdict | What was computed |
|---|---|---|---|
| 7 (odd distinct covering) | $25 | Not settleable in practice | [Computed] plain SAT (CaDiCaL) did not finish lcm 945 in 6 minutes; the known Lean-checked bound is lcm > 10⁴ |
| 19 (EFL) | $500 | Not settleable (no explicit N₀) | – |
| 50 (Schoenberg density) | $250 | Not settleable | – |
| 64 (2^k cycles) | $1000 | Not settleable in practice | – (verified bound is 23 vertices) |
| 99 (unit triangles) | $100 | Not settleable | – |
| 101 / 588 (4-point lines) | $100 each | Not settleable | [Proved] #588 at k = 4 is #101. [Computed] simulated annealing on grid subsets: best 4-lines/n² falls from 0.047 (n = 16) to 0.015 (n = 140), consistent with ~n^1.5, far from c·n² |
| 107 (Erdős–Szekeres) | $500 | Not settleable | – (page text could not be fetched) |
| 128 (triangle-free, n²/50) | $250 | Falsifiable in principle, no counterexample | [Proved] for weighted blow-ups the inner minimum has an optimum with at most one fractional coordinate, giving exact enumeration. [Computed] all connected triangle-free twin-free graphs with min degree ≥ 2 on 5–12 vertices (257,486 at n = 12): best ratio exactly 1 (C₅-type, Petersen); no ratio above 1. The outer weight optimization is local (SLSQP), so this is strong evidence, not proof |
| 552 (R(C₄, S_n)) | $100 | Not settleable | – |
| 634 (congruent triangles) | $25 | Not settleable | [Computed] list of composite n not covered by the known sound families (smallest: 14, 15, 21, 22); an upper bound on what is open, since Bonfioli's (unread) list has about 12 more tileable values ≤ 200 |
| 647 (τ(m) + m) | £25 | Verifiable only by a witness | [Computed] independent sieve to 10⁸ reproduces exactly {2, 3, 4, 5, 6, 8, 10, 12, 24}; this folder adds nothing beyond `partial/647` (no solution in (24, 10¹²]) |

**Outcome.** No prize on the list can be settled by a finite computation at present. The only cash item that is both reachable and finite is auditing Zhang's claimed proof of Erdős 114.

## AI use

The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
