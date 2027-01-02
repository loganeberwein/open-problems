# Erdős Problem #1141: 1722 is the largest [Reduction: from GRH; not yet fully Lean-verified]

**Problem** ([erdosproblems.com/1141](https://www.erdosproblems.com/1141), OEIS [A214583](https://oeis.org/A214583)). Call $n$ *good* if $n-k^2$ is prime for every $k$ with $k^2<n$ and $\gcd(k,n)=1$. Erdős asked whether a specific number is the largest good $n$; the number he named (968) is wrong, and the known good numbers end at 1722. Alexeev–Putterman–Sawhney–Sellke–Valiant (arXiv:2604.06609) proved there are only finitely many, but their argument is ineffective (it goes through Siegel's theorem).

**Result.** From GRH for the real characters $\chi_D$, $D>0$, it follows that no $n\ge1{,}499{,}758{,}878$ is good, and with an exhaustive search that the good $n\ge2$ are exactly the 41 terms of A214583, so **1722 is the largest**. The Riemann Hypothesis for $\zeta$ is not used.

**GRH.** GRH for Dirichlet L-functions was announced by Alpöge (November 2026) and has a public Lean proof, [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis), whose own Comparator check allows only `propext`, `Classical.choice` and `Quot.sound`; we did not build it. The Lean FRO and Mathlib Initiative [joint statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) certifies the Riemann Hypothesis and does not mention GRH. Andrew Sutherland's [published checks](https://math.mit.edu/~drew/grh/) of Alpöge's original library, with independent kernels and Comparator against a Mathlib-only challenge, do cover the Dirichlet L-function statements. It is not yet refereed.

**Our step.** Our own derivation from GRH, including the Lippmann–McGown explicit bound, is not yet formalized, so the #1141 result is **not yet fully Lean-verified**.

**Correction (December 2026): the old Lemma A was erroneous.** The first version used $C_1=0.047$, which comes from a typo in Table 1 of Lippmann–McGown; their own formula (1) at $X_0=2^{11}$ gives $\gamma+2-\log4\pi+1.84/\sqrt{X_0}=0.0869$. It also read a column of their Table 3 transposed. [`paper/erdos1141.tex`](paper/erdos1141.tex) has been rewritten: every estimate is checked in exact rational arithmetic ([`exact/`](exact/)), the threshold is $1{,}499{,}758{,}878$, and an erratum section records both errors. Of the files in `code/`, only the exhaustive search (`s.c` and its logs) is still used.

**Proof in plain terms.**
1. Every good $n>4$ is even and not a perfect square (look at $k=1$).
2. For such $n$, GRH for $L(s,\chi_D)$ and Lippmann–McGown Prop. 1(2) give a small prime $p\nmid n$ with $n$ a square mod $p$.
3. Then $p$ divides $n-k^2$ for $k$ in two residue classes mod $p$. A count (Lemmas B and C of the paper) shows that for every $n\ge1{,}499{,}758{,}878$ some such $k<\sqrt n$ coprime to $n$ has $n-k^2$ composite. The range up to $10^{500}$ is covered by exact computer sweeps and the rest by a hand argument (see [`exact/README.md`](exact/README.md)).
4. The computer search of every $n<1.18\cdot10^{12}$ (`code/s.c`) finds only the 41 known terms.

**Status.** **The derivation in the paper is not verified in Lean.** A replacement for Lippmann–McGown Prop. 1(2), with different constants, is now proved in Lean from GRH ([`erdos-1141/analytic/`](../../erdos-1141/analytic/): `fejer_lower_bound`, `lemmaA_input`). The paper does not use it yet, and the sweeps, Lemmas B and C and the search are not in Lean, so the result is not Lean-verified. The written argument is `paper/erdos1141.pdf`, with `exact/README.md`. The numerical parts are computer verifications.

**Files** (`exact/`, current)
- `exact1141.py`, `sweep3.py`, `final_sweep.py`, `block_sweep.py`: the exact sweeps (need `sympy`).
- `maxcov.c`, `jm.py`, `bf.py`: the exact cover table and its brute-force cross-check.

**Files** (`covering/`): covering-tree and continued-fraction experiments for the range below the threshold. The theorem does not depend on them.

**Files** (`code/`, old argument)
- `s.c`: exhaustive search. Build with `gcc -O3 -o s s.c`, run with `./s LO HI`.
- `lemA2.py`, `final2.py`: floating-point verification of Lemmas A and B (mpmath at 50 digits; no interval arithmetic). They import `n0.py` and `final.py`; run `python3 final2.py`.
- `tail.py`: sanity check of the tail inequalities ($n\ge10^{20050}$).
- `search_logs.txt`: search output for $[2,1.18\cdot10^{12})$, with no gaps.

**AI use.** The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

**Credits.** APSSV for finiteness; Pollack for the input they used; Alpöge for GRH; Lippmann–McGown, Bennett–Martin–O'Bryant–Rechnitzer, Robin, and Rosser–Schoenfeld for the explicit estimates.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
