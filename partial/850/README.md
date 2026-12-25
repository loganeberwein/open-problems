# Erdős Problem #850 — partial results

**Problem** ([erdosproblems.com/850](https://www.erdosproblems.com/850), the Erdős–Woods problem for three shifts). Can there be two distinct positive integers x, y such that x and y have the same prime factors, x+1 and y+1 have the same prime factors, and x+2 and y+2 have the same prime factors? **Prize:** none listed.

**Status of the problem** (as of 2026-12-09): open. For two shifts (x, x+1) the family x = 2(2^r − 1), y = x(x+2) works, as does Makowski's x = 75, y = 1215. Erdős asked whether there are any other two-shift examples; no others are known (OEIS A343101). Langevin, and Shorey–Tijdeman, showed that abc (Baker's explicit form) implies the answer for three shifts is no.

Notation: rad(N) is the product of the distinct primes dividing N; v_p(N) is the exponent of p in N; R = rad(x(x+1)(x+2)). Throughout, (x, y) denotes a hypothetical solution with x < y.

Labels follow the repository convention: [Proved], [Reduction], [Computed], [Heuristic], [Conjecture]. Results 1–4 were posted 2026-11-25. Results 5–22 come from a session of 2026-12-08/09 (Claude Opus 5.5 plus Sonnet 5.5 subagents). Proofs marked "sketch" give every step but compress routine case checks; the case checks were done in the session.

## Results

### Reductions and elementary facts

1. **[Reduction]** *Key reduction.* Every prime dividing x+c also divides y+c, hence divides y − x. So R divides y − x, and y > R. With n = y + 1 this gives rad((n−1)n(n+1)) < n − 1. Hence #850 follows from: **rad((n−1)n(n+1)) ≥ n − 1 for every n ≥ 2.**
2. **[Proved]** *Special cases of that inequality.* It holds whenever one of n−1, n, n+1 is squarefree, and for odd n whenever (n−1)/2 or (n+1)/2 is squarefree. (Checked by hand; see the 2026-11-25 version of this file for the short argument.)
3. **[Proved]** *Why the two-shift family cannot extend.* For x = 2(2^r − 1), y = x(x+2): y + 2 = (x+1)² + 1 ≡ 2 (mod 4) would need to be a power of 2. It is not.
4. **[Computed]** rad((n−1)n(n+1)) ≥ n − 1 for every n ≤ 2·10^7 (exhaustive). The ratio rad/(n−1) is never below about 4.4 (minimum at n = 49).

### Unconditional theorems on special shapes

5. **[Proved, sketch]** *Theorem A (same Pell equation).* There is no solution in which x(x+2) and y(y+2) have the same squarefree part.
   Write x(x+2) = d·a² and y(y+2) = d·b², so (x+1)² − d·a² = 1 and (y+1)² − d·b² = 1. Both x+1 and y+1 are then half of terms V_m, V_n (m < n) of the Lucas companion sequence with P = 2t, Q = 1, where (t, s) is the fundamental solution. The primes of V_n are primes of U_{2n}. By Carmichael's primitive divisor theorem, U_{2n} has a prime that divides no earlier U_k whenever 2n ∉ {1, 2, 6}. That prime divides y+1 but not x+1 (it would have to divide U_{2m} with 2m < 2n). So rad(x+1) ≠ rad(y+1) unless n = 3. The case n = 3 (m = 1 or 2) is checked by hand: V_3/2 = t(4t² − 3) and V_2/2 = 2t² − 1, and neither radical can match unless t = 1.
6. **[Proved, sketch]** *Theorem B (no prime-power shift).* In a solution, none of x, x+1, x+2 is a prime power.
   If x+c = p^a, then y+c = p^b with b > a, and a neighbouring shift becomes p^a ± 1 against p^b ± 1. By Zsigmondy's theorem, p^{2b} − 1 (or p^b − 1) has a primitive prime divisor that cannot divide the corresponding x-side term. The Zsigmondy exceptions (p = 2 with exponent 6, and p + 1 a power of 2) were checked by hand in the session. Example: x = 2, y = 8 matches at shifts 0 and 1 but fails at shift 2 (4 versus 10).
7. **[Proved]** *No polynomial map generates solutions* (Sonnet subagent proof, with the degree-2 case checked in sympy; not separately refereed). For any non-constant φ ∈ Q[x] with φ ≠ x, the conditions rad(φ(x)+c) = rad(x+c) for c = 0, 1, 2 hold for only finitely many positive integers x. The proof uses the S-unit theorem and Mason–Stothers to force deg φ ≤ 3, then a case check: the only degree-2 two-shift maps are x(x+2), x(x+4)/2 and x² + 4x + 2, and each fails the third shift.

### Exact structure of any solution

8. **[Proved]** *Triangle rule.* At a prime p dividing x+c, put e = v_p(x+c), f = v_p(y+c), m = v_p(y − x). Since (y+c) − (x+c) = y − x, the smallest of e, f, m occurs at least twice. So at each such p there are exactly three cases: e = f ≤ m (no change), e = m < f (**gain**), or f = m < e (**loss**).
9. **[Proved]** *Every shift needs a gain prime.* If no prime of x+c is a gain prime, then y+c divides x+c, so y ≤ x. Hence every shift c ∈ {0, 1, 2} has a prime p with v_p(y − x) = v_p(x+c) < v_p(y+c). For a prime dividing x+c exactly once and not dividing (y−x)/R, a gain means p² divides y+c.
10. **[Reduction]** *gcd system.* Put G_c = gcd(x+c, y+c), x+c = G_c·A_c, y+c = G_c·B_c. Then y − x = k·G_0G_1G_2 for an integer k ≥ 1, and B_c − A_c = k·(product of the other two G's). The integer k is the only unknown that can carry primes outside R.
11. **[Proved, except at the prime 3]** *The divisibility subcase (x odd, every x+c divides y+c).* Here y = x + k·x(x+1)(x+2), and
    - y/x = (1 + 2k) + k·x(x+3), whose primes all divide both x and 1 + 2k;
    - (y+2)/(x+2) ≡ 1 + 2k modulo every prime of x+2;
    - (y+1)/(x+1) = (1 − k) + k(x+1)².

    Every prime p of y/x divides 1 + 2k and not k, so v_p(k·x(x+3)) = v_p(x) for p ≠ 3. If no prime p ≠ 3 has v_p(1 + 2k) = v_p(x) exactly, then v_p(y/x) ≤ v_p(1 + 2k) at every p ≠ 3, so the part of y/x prime to 3 divides 1 + 2k. Since y/x > k·x², this forces x = 1 once the power of 3 is controlled; the prime 3 needs a separate check that was not written out. So any solution in this subcase needs, at each shift, a prime where an exponent coincides exactly (v_p(1+2k) = v_p(x) at shift 0, the analogue with x+2 at shift 2, and v_p(1 − k) = 2·v_p(x+1) at shift 1). The case k = 1, where 1 + 2k = 3 and only the prime 3 is in play, was ruled out by a separate argument in the session.

### Reformulations

12. **[Reduction]** *Unit-order form.* Put u = y + 1, v = x + 1, u² − 1 = d·s², v² − 1 = d′·s′², and ε = u + s√d, ε′ = v + s′√d′ (norm-1 units). For an odd prime p, modulo a prime above p: p | y iff ε ≡ 1 (order 1); p | y+2 iff ε ≡ −1 (order 2); p | y+1 iff ε² ≡ −1 (order 4). So, up to the prime 2, **#850 is equivalent to: there are no two distinct norm-1 units ε, ε′ (of this form) such that, for every odd prime p and each k ∈ {1, 2, 4}, ε has order k mod p exactly when ε′ does.** Equivalently, x, x+1, x+2 are (up to powers of 2) the Φ₁, Φ₄, Φ₂ parts of ε, where Φ_k is the k-th cyclotomic polynomial.
13. **[Reduction]** *Ladder of support problems.* The same condition asked for other sets of orders:

    | Orders that must match | Status |
    |---|---|
    | {1, 2} | False: x = 4, y = 16 (rad 4 = rad 16, rad 6 = rad 18). |
    | {1, 2, 4} | This is #850. |
    | every n | True: the Erdős support problem, solved by Corrales-Rodrigáñez and Schoof (J. Number Theory 64, 1997), including number fields. |

14. **[Proved]** *The full-ladder condition implies #850.* If the orders match at every level n, Corrales–Schoof give ε′ = ε^k in Q(√d, √d′). If d ≠ d′, the automorphism fixing √d and negating √d′ fixes ε and inverts ε′, so ε′² = 1, impossible. If d = d′, Theorem A applies. So a "level-raising lemma" (matching at {1, 2, 4} forces matching at every level) would prove #850 without abc. That lemma is **equivalent to #850 itself**, so this is a restatement, not progress, until someone has a mechanism for it.
15. **[Proved]** *Orders 1, 2, 4 carry no information about odd primes of order 8.* Res(Φ_m, Φ_n) is 1 unless n/m is a prime power p^k, and then it is a power of p (Apostol). Since 8/1, 8/2, 8/4 are powers of 2, no odd prime divides both ε⁴ + 1 and ε⁴ − 1. So level-raising cannot come from algebraic identities or prime-by-prime arguments; only a global link between ε and ε′ could supply it.
16. **[Reduction]** *Frey-curve form.* For odd t, E_t: Y² = X(X − t)(X + t + 2) has discriminant 16·(2t(t+1)(t+2))², and its bad odd primes are exactly those dividing t(t+1)(t+2), all multiplicative. A solution gives E_x, E_y with the same bad odd primes **and** the same 2-torsion point (0, t or −t−2) collapsing mod p at every bad prime. Matching only the bad primes is the weaker "total radical" condition (item 21).

### Limits on what a proof can look like

17. **[Proved]** *The only fixed exponent the problem supplies is 2.* If A, B are products of powers of t, t+1, t+2 with no common factor and A − B is a nonzero constant, Mason–Stothers forces deg A ≤ 2. So the only such identity is (t+1)² − t(t+2) = 1. This square is exactly what the abc proof uses (abc on y(y+2) + 1 = (y+1)² gives y² ≪ R^{1+ε} < y^{1+ε}). Modularity / level-lowering (the Fermat route) needs one exponent ≥ 5 at every bad prime, and item 16's data puts no condition on exponents prime by prime (a Tate curve with the same collapsing point exists for every exponent). So the Wiles–Ribet route cannot start.
18. **[Proved]** *Function-field version, and what it rules out.* In ℂ[t] there is no solution: if N is the number of distinct roots of x(x+1)(x+2), Mason–Stothers on y + 1 = (y+1) gives deg y ≤ N − 1, likewise deg x ≤ N − 1, while a degree-N polynomial divides y − x ≠ 0. The same three lines kill the **two-shift** version, which is false over ℤ (item 13). So any proof over ℤ must use the third shift, and it can enter only through the exponent-2 identity of item 17.
19. **[Heuristic]** *What a non-abc proof must do.* Every known source of two-shift (orders {1, 2}) pairs is one squaring (Chebyshev T₂) step, and squaring sends order-4 primes to order 2, which breaks the third shift. A proof that avoids size bounds would need to show squaring is the only source of two-shift pairs. That is the open two-shift classification question Erdős asked, so #850 without abc looks at least as hard as that question.

### Computations

20. **[Computed]**
    - rad(n(n+1)(n+2)) ≥ 3n for every n ≤ 10^9 (segmented sieve, `code/rad3.c`); the smallest exponent log R/log n is 1.39, at n = 4374. So no solution has y ≤ 10^9.
    - Two-shift solutions rad(x) = rad(y), rad(x+1) = rad(y+1) with x ≤ 10^8, y ≤ 10^18 (smooth-number search, `code/k2big.c`): 26 found, all in the squaring family or 75/1215; none satisfies the third shift.
    - Consecutive triples of 41-smooth numbers up to 10^18 (`code/smooth.c`): 141 triples, and no two share all three per-shift prime sets. Given the completeness of Lehmer's/Størmer's lists for smooth consecutive pairs, R must have a prime factor ≥ 43.
    - Same-d Pell test of item 5 (`code/pell2.py`): for squarefree d < 400 and indices up to 60, 428,340 index pairs, zero radical coincidences, matching Theorem A.
    - 55 near-solutions (two shifts match exactly, third shift off by few primes) are listed in `code/near_solutions.txt`. All have different squarefree parts, so Theorem A does not explain them; all arise from one squaring step.
    - Modular degree of the Frey family E_m: Y² = X(X+1)(X+m²) over 156 curves (`code/cong2.py`, `code/iso.py`): max log(deg)/log N = 1.52, against the 7/3 that would suffice for #850.
21. **[Computed]** *Fake world: total radical only* (`code/tot.c`). Requiring only rad(x(x+1)(x+2)) = rad(y(y+1)(y+2)), with the assignment of primes to shifts forgotten, there are 18 collisions up to 3·10^7. None is a #850 solution, so the per-shift assignment is exactly what any proof must use.
22. **[Computed]** *Integer toy of item 12* (`code/levels_integer_toy.c`). For ordinary integers a < b ≤ 2·10^8 with rad(a−1) = rad(b−1) and rad(a+1) = rad(b+1), there are 27 pairs (`code/levels_integer_toy_pairs.txt`), mostly with b ≈ a²/2; none also has rad(a²+1) = rad(b²+1), and none matches at the order-3 or order-8 factors either.

## Routes tried and why they failed

- **Unconditional proof of item 1's inequality.** It is a quality-2 case of abc. The best unconditional bound (Stewart–Yu) gives only R ≫ (log n)³-type growth; Matveev-type S-unit bounds depend on the number of primes and give nothing uniform.
- **Auxiliary polynomial / Thue–Siegel–Stepanov.** Any polynomial F with v_p(F(n)) ≥ v_p(n+c) − 1 must vanish at 0, −1, −2, so |F(n)| ≍ n³, one power above what is needed. A lattice search (degree < 8) confirmed n(n+1)(n+2)/6 is the shortest such element.
- **p-derivations (Buium) and arithmetic derivatives.** They detect repeated primes but are astronomically large or not shift-invariant; size-minimizing CRT lifts are circular.
- **Frobenius by power maps; generator attacks.** The gain grows like log N while the cost grows like N; no support-preserving map of infinite order exists (item 7).
- **Modular degree / Faltings height of the Frey family.** Would need deg φ_m ≪ N^{7/3−δ}; no unconditional bound of that strength exists, though the data (item 20) sits far below it.
- **Modularity / level-lowering.** Dead for a stated reason: no exponent ≥ 5 is forced (item 17).
- **Primitive divisors across two Pell sequences.** Works within one sequence (Theorem A); across two different d, a primitive prime of one sequence can first appear at any index dividing p ± 1 in the other, so nothing clashes.
- **Gluing E_x and E_y along matched 2-torsion (Frey–Kani).** Gives one abelian surface with small conductor, but its exponents are combinations of the free exponents, so no ℓ is forced, and finiteness for fixed R is already known.
- **Residue-capacity ("jet-Hall") lemmas, September 2026 campaign.** A family of Hall-type statements asking every repeated prime-power layer of n(n+1)(n+2) to be paid for by radical primes reachable through residue transport. The global version is equivalent to the key inequality of item 1, and a chain of implications among the variants was established (Fallback-Hall ⇒ Global Jet-Hall ⇒ the inequality, for odd n). Two negative results came out of it: no fixed finite collection of residues or Fermat quotients can bound the repeated-prime mass (CRT keeps the queried data fixed while planting an arbitrarily large p² at an unseen prime), and the obstruction is congestion — one small prime can witness many layers at once (at n = 9802 the prime 13 witnesses all four repeated layers of 9801 = 3⁴·11²). A proved congestion bound showed a large repeated block can be starved of radical capacity only when both neighbours are themselves very powerful, which relocates the difficulty to the abc-type regime rather than removing it. The full statements were not preserved in a form suitable for publication.
- **Sieve, local solvability, amplification, counting, pair L-functions, 𝔽_p[t] (Frobenius), negative integers ((−4, 2) works), rings of integers.** Each has a fake world satisfying every ingredient of the attempted argument while the target fails (or is trivial), so none can prove #850.

## If Alpöge's announced abc is effective

**[Reduction]** If abc holds in the explicit form c ≤ κ·rad(abc)^{1+ε} with ε < 1, then item 17's identity gives a contradiction for all y ≥ κ^{1/(1−ε)}. With the search of item 20 (y ≤ 10^9), any κ below about 10^8 at ε = 0.1 settles #850 outright. An ineffective abc gives only finitely many solutions.

## Code

`code/` holds the C and Python sources named above, plus `near_solutions.txt` and `levels_integer_toy_pairs.txt`. Compile the C files with `gcc -O2`; the Python files use cypari2.

## AI use

The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
