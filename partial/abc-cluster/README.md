# Erdős problems that reduce to abc — catalog and effective thresholds

In December 2026 Levent Alpöge announced proofs of a strong form of abc over number fields, effective Roth, effective Mordell, Vojta and related results; as of 2026-12-09 the proofs are not public. This page records which open Erdős problems those results would touch, which reductions are already in the literature (so carry no new credit), and the exact finite check each problem would still need if the announced abc is **effective**.

Labels follow the repository convention: [Proved], [Reduction], [Computed], [Heuristic], [Conjecture].

## Scope

[Heuristic] A screen of the 118 open number-theory Erdős problems tagged primes, powerful numbers, factorials, divisors or irrationality (statements from google-deepmind/formal-conjectures), plus a keyword screen of all 1,884 open statements in formal-conjectures, found that the abc-reducible pool on the Erdős list is about five problems: #850, #364, #366, #367/#935 and #936. Problems about where primes sit (sieve, prime gaps, smooth numbers in short intervals) do not reduce to abc, which bounds a single relation a + b = c.

## Catalog

| Problem | What abc gives | Novel? | Effective threshold, if abc holds as c ≤ κ·rad(abc)^{1+ε} | Computed so far |
|---|---|---|---|---|
| #850 (three shifts, equal radicals) | "no", via (y+1)² = y(y+2) + 1 with rad ≤ y (quality 2) | No (Langevin; Shorey–Tijdeman) | needs ε < 1; check y ≤ κ^{1/(1−ε)} roughly | no solution with y ≤ 10⁹ (`../850`) |
| #364 (three consecutive powerful) | finitely many, via (n+1)² = n(n+2) + 1 (quality > 4/3) | No | needs ε < 1/3; check n+1 ≤ κ^{1/(1/2 − 3ε/2)} | Pell families with b·f ≤ 10⁶, middle term < 10⁵⁰⁰⁰ (`../364`) |
| #366 (n 2-full, n+1 3-full) | finitely many, via (1, n, n+1) (quality > 6/5) | No | needs ε < 1/5; check n+1 ≤ κ^{1/(1/6 − 5ε/6)} | none with n < 10²⁴ (`../366`) |
| #936 (2ⁿ ± 1, n! ± 1 powerful) | finitely many | No: the problem page credits Cushing–Pascoe (n! ± 1) and CrowdMath (2ⁿ ± 1) | – | – |
| #367 / #935 (powerful part of k consecutive integers), k = 3 | powerful part ≪ n^{2+o(1)}, via m(m+2) + 1 = (m+1)² | Probably not (formal-conjectures cites Feng et al. for #935) | – | – |

**[Reduction] Derivation of the #367/#935 k = 3 bound.** Let P = m(m+1)(m+2) and B the product of its powerful parts. abc on (m(m+2), 1, (m+1)²) gives (m+1)² ≲ rad(P)^{1+ε}, and rad(P) ≲ P/√B, so B ≲ n^{2+2ε}. van Doorn's lower bound n²·log n infinitely often shows the shape is best possible. For k = 4 the matching identity n(n+3) = (n+1)(n+2) − 2 gives only rad ≳ n^{2−ε} where n³ is needed, so general k needs a Vojta-type (n-conjecture) statement, not plain abc.

**[Heuristic] Other possible footholds.**
- #684: Mahler's theorem behind f(n) → ∞ rests on Thue–Siegel–Roth, so an effective Roth makes it effective, but only with a weak bound.
- #406 (powers of 2 with only digits 0 and 1 in base 3) is a Furstenberg-type problem; neither abc nor the subspace theorem is known to touch it. It is a test of whether the new machinery reaches beyond Diophantine geometry.
- #324 and #849: Vojta / Bombieri–Lang give exceptional sets, not "no solutions"; the curves in #849 vary, so uniform Mordell does not apply directly.

## The binding question is effectivity

[Reduction] For #850, #364 and #366, an ineffective abc gives only finiteness, which does not answer the question. An explicit κ and ε turns each into the finite check in the table, and the computed ranges already cover part of it: for #850, any κ below about 10⁸ at ε = 0.1 settles the problem outright.

## AI use

The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
