# Two blocking roots: Erdős–Turán additive bases, and squarefree gaps

Several Erdős problems were triaged as blocked by one of two classical open problems. This folder records a barrier-map pass on each root: the fake worlds that limit any proof, one finite reformulation with new exact data, and two reframings that turned out to be renamings.

- **Root 1, the Erdős–Turán conjecture for additive bases**, behind Erdős #28, #40 and #66.
- **Root 2, long runs of non-squarefree integers (squarefree numbers in short intervals)**, behind Erdős #208 and #145.

Labels follow the repository convention: [Proved], [Reduction], [Computed], [Heuristic], [Conjecture].

## Root 1: Erdős–Turán (#28, #40, #66)

**Problem.** If A ⊆ ℕ and every large integer is a sum a + a′ of two elements of A, must the representation function r_A(n) be unbounded? Known: r_A cannot be bounded by 5 (Grekos et al.), improved to 7 (Borwein et al.).

**Fake worlds** (each satisfies the hypotheses with bounded representations, so a proof must use what the fake lacks):
- **Integers instead of naturals.** Nathanson: there is A ⊆ ℤ with 1 ≤ r_A(n) ≤ 2 for every integer n. A proof must use that A lies in the positive integers, ordered from 0 upward.
- **ℤ/m.** Ruzsa numbers R_m are bounded (by 192) for every m. Wrap-around arithmetic allows bounded representations; a proof must use that the problem lives in one interval.
- **Averages.** Ruzsa (1990): a basis of ℕ with r_A bounded in mean square. Chen: a basis with r_A(n) = 2 on a set of density one. A proof needs pointwise information, not averages.
- **[Proved] Fractional weights.** Weight each n by the n-th coefficient of (1 − z)^{−1/2}, about 1/√(πn). Squaring the series gives 1/(1 − z), so every n gets total weight exactly 1. This satisfies every counting and size inequality, so a proof must use that A is a genuine 0/1 set.

**[Reduction] Finite reformulation.** By compactness, Erdős–Turán is equivalent to: for every K there is an N such that no A ⊆ [0, N] with A + A ⊇ [0, N] has every n ≤ N represented at most K times (counting a + a′ with a ≤ a′). Each K is a finite check.

**[Computed] Exact thresholds** (SAT, CaDiCaL; `et.py`, rerun 2026-12-09 for K ≤ 2):

| K | Possible up to N | First N where impossible |
|---|---|---|
| 1 | 5 | 6 |
| 2 | 55 | 56 |
| 3 | at least 240 | not determined (N = 300 unfinished after about 12 minutes) |

Example for K = 2: {0, 1, 2, 4, 5, 7, 11, 16, 19, 24, 32, 40, 45, 52, 55} covers [0, 55] with every n represented at most twice. [Heuristic] The threshold grows at least ×11 per step of K; two data points cannot distinguish exponential from faster growth. Novelty of these values was not checked.

**Reframing tried and killed.** If the conjecture failed, the generating function of A would have to be flat in an averaged sense (L⁴ norm controlled by L² norm). Ruzsa's mean-square basis already satisfies that, so the route proves nothing: a renaming of the averaging problem.

**Next step.** The exact threshold for K = 3 with a stronger encoding (symmetry breaking, both cores), then the structure of the extremal sets. Data, not a proof.

## Root 2: squarefree gaps (#208, #145)

**Problem.** How long can a run of consecutive integers up to x be, if every member is divisible by a square greater than 1?

**The wall.** Small primes can be aligned by the Chinese remainder theorem, which gives runs of length about log x / log log x. Large primes force counting integer pairs (m, p) with mp² within H of x: lattice points near a curve.

**[Heuristic] Fake world.** Convex curves of the same smoothness can carry many lattice points on or near them (Jarník's construction). So methods using only the curve's smoothness are stuck at the known exponent; a proof must use the arithmetic of near-solutions to x + h = mp², which only abc is known to supply.

**[Proved] Reframing tried and killed.** Pair two bad numbers in the run and turn each pair into a Pell-type equation mp² − m′p′² = k with |k| < H. Each equation has O(log x) solutions, but summing over all M² choices of (m, m′) gives a bound weaker than the trivial one. A renaming.

## Code
- `et.py N`: prints, for K = 1, 2, …, the largest N for which a K-bounded basis of [0, N] exists, searching up to N. Needs `pip install python-sat`.

## AI use

The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
