# Erdős Problem #1139

## Statement

Let $u_1 < u_2 < \cdots$ be the positive integers with at most two prime factors, counted
with multiplicity (that is, $\Omega(u_k) \le 2$). Is it true that

$$\limsup_{k\to\infty} \frac{u_{k+1}-u_k}{\log k} = \infty \;?$$

The statement counts prime factors with multiplicity, as in
[OEIS A037143](https://oeis.org/A037143) (linked from the problem page).

The result is a complete, machine-checked proof, by a route different from Liam Price's
earlier proof claim. Everything used beyond Mathlib, including the input from OpenAI's work
on long gaps between primes, is proved in [`lean/`](lean/); nothing is assumed.

- Problem page: T. F. Bloom, Erdős Problem #1139, <https://www.erdosproblems.com/1139>, accessed 2026-12-25
- Forum thread: <https://www.erdosproblems.com/forum/thread/1139>
- Formal statement (google-deepmind/formal-conjectures):
  <https://google-deepmind.github.io/formal-conjectures/FormalConjectures/ErdosProblems/1139.html>
- Key input, OpenAI, *Improved Long Gaps Between Primes*:
  <https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf>
- Citation: release 1139-v2.0, Zenodo DOI
  [10.5281/zenodo.24241059](https://doi.org/10.5281/zenodo.24241059)

## Proof summary (plain language)

Fix $C \ge 1$ and a large $x$. We build a run of about $3Cx$ consecutive integers, each
with at least three prime factors, located below roughly $e^{2x}$. That gives gaps of
size about $(3C/2)\log k$ in the sequence $u_k$, and since $C$ is arbitrary the limsup is
infinite.

1. **Erdős–Rankin construction.** For each prime $p \le x$ choose a residue $a_p$. Then
   pick $b$ by the Chinese remainder theorem with $b \equiv -a_p \pmod p$, so $p$
   divides $b + Qt + j$ whenever $j \equiv a_p \pmod p$, where $Q = \prod_{p \le x} p$.
2. **Every position is hit, and almost every position twice.** At scale $y = x/4$: residue
   $a_p = 0$ for the small and large primes of OpenAI's zero cover, and a greedy choice for
   the auxiliary range. The few survivors number fewer than the primes in $(x/4, x]$
   (Chebyshev), so each survivor gets its own prime there. A position hit only once has at
   most one divisor in a fixed finite set $F$ of primes with $\sum_{p \in F} 1/p$ large, and
   a second-moment bound shows there are at most $\delta x$ such positions.
3. **Two chosen prime factors give three.** If two distinct chosen primes $p, q \le x$
   divide $n = b + Qt + j$, then $pq \le x^2$, which is far smaller than $n$. So
   $n = pq \cdot m$ with $m \ge 2$, and $\Omega(n) \ge 3$.
4. **Positions hit only once.** The set $S_1$ of positions hit exactly once has size
   $o(x)$, so at most $\delta x$. A strengthened form of OpenAI's Proposition 1.2 then
   gives a $t$ such that every $b + Qt + s$, $s \in S_1$, has an extra prime factor
   $p > \lfloor x \rfloor$ with $p\lfloor x \rfloor < b + Qt + s$. Together with the
   small prime $q \le \lfloor x \rfloor$ that hits $s$, this gives two distinct primes
   whose product is below the number, so again $\Omega \ge 3$. **This strengthened
   proposition is verified in Lean in this folder.**

## Statement in Lean compared with the paper

[`lean/Statement.lean`](lean/Statement.lean) restates the headline theorem with its one definition.
The paper is [`papers/erdos-1139/paper.pdf`](../papers/erdos-1139/paper.pdf).

| Paper (Theorem 1.1) | Lean (`Statement.erdos_1139`) |
|---|---|
| $\limsup_{k\to\infty}(u_{k+1}-u_k)/\log k=\infty$, with $u_1<u_2<\cdots$ the integers having $\Omega\le2$ | `atTop.limsup (fun k => ((u (k+1) - u k) / Real.log (k+1) : EReal)) = ⊤`, with `u = Nat.nth (fun n => 0 < n ∧ Ω n ≤ 2)` |

Differences:

- **Indexing.** `Nat.nth` counts from 0, so Lean's `u k` is the paper's $u_{k+1}$, and Lean's term `k` is the paper's term $k+1$.
- **First term.** The paper's term at $k=1$ divides by $\log 1=0$ and is undefined. In Lean, division in the extended reals gives it the value 0. One term does not affect a limit superior.
- **Values.** The quotient and limsup are taken in `EReal`, so `⊤` is the paper's $\infty$.
- **"At most two prime factors"** is read as $\Omega(n)\le 2$, counted with multiplicity, including $n=1$. This is the reading of the formal-conjectures statement, which Lean copies verbatim.
- No hypotheses are added, and the Lean statement is neither weaker nor stronger.

## Verification status

| Component | Status |
|---|---|
| Strengthened Proposition 1.2 (`short_translates_divisor`, `short_translates_divisor_with_sieveDelta`) | **Lean-verified** |
| Covering construction (`eventually_cover_residues`, step 2) | **Lean-verified**, in [`lean/Erdos1139Cover.lean`](lean/Erdos1139Cover.lean) |
| Reduction to `short_translates_divisor` (steps 1, 3, 4; CRT; Ω ≥ 3; size of N; `Nat.nth` gap; `EReal` limsup) | **Lean-verified**, in [`lean/Erdos1139Sketch.lean`](lean/Erdos1139Sketch.lean) |
| Full Lean proof of `erdos_1139` (statement copied verbatim from formal-conjectures) | **Lean-verified**, axioms `propext`, `Classical.choice`, `Quot.sound` only |

[`lean/Erdos1139Official.lean`](lean/Erdos1139Official.lean) restates the formal-conjectures
theorem verbatim (only imports adapted) and proves it by `exact Erdos1139Sketch.erdos_1139`.
CI checks all five Lean files for `sorry`, `admit`, `native_decide` and `axiom`, and checks
that each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
`lean/Challenge.lean` is OpenAI's Comparator reference statement, deliberately left with `sorry`; nothing the main theorem depends on imports it.

What was changed relative to OpenAI's repository, with the exact Lean statements and the
axiom output, is in [`lean/CHANGES.md`](lean/CHANGES.md). The diff is
[`short_translates_divisor.diff`](short_translates_divisor.diff).

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean v4.33.0) and
Mathlib revision are pinned by `lean/lean-toolchain` and `lean/lake-manifest.json`.

```sh
cd 1139/lean
lake exe cache get
lake build
```

A local build takes about an hour after the Mathlib cache is downloaded: about 51 minutes for
`LongGapsBetweenPrimes.lean`, plus about 14 minutes for `Erdos1139Cover.lean` and about 21 minutes
for `Erdos1139Sketch.lean` (see [`lean/CHANGES.md`](lean/CHANGES.md)). The
GitHub Actions workflow [`lean-1139.yml`](../.github/workflows/lean-1139.yml) runs the same
build on GitHub's runners. It fails if `sorry`, `admit` or `native_decide` appears in
`LongGapsBetweenPrimes.lean`, `Erdos1139Cover.lean`, `Erdos1139Sketch.lean`,
`Erdos1139Official.lean` or `Statement.lean`.

## AI assistance

The proofs were found with Claude Opus (Anthropic) and checked with ChatGPT (OpenAI), and formalized in Lean with Claude Code; the text was drafted with Claude and ChatGPT. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

The key input is OpenAI's Proposition 1.2 (*Short translates*) and its Lean formalization in
[openai/LongGapsBetweenPrimes](https://github.com/openai/LongGapsBetweenPrimes), released in
September 2026. That paper's abstract says "The proof is due to GPT 6 Astra."

## Independent check

[Erdős Problem a Day](https://erdosproblemaday.com/day/1139-eberwein-lean-proof-rebuilt)
rebuilt release 1139-v2.0 on 16 November 2026 and confirmed that `erdos_1139` depends
only on `propext`, `Classical.choice` and `Quot.sound`. They checked the statement against
Formal Conjectures' statement compiled with only Mathlib in scope, and Lean rejected the
proof at three altered statements. Their check is a machine check.

## Prior work and credits

On the [forum thread](https://www.erdosproblems.com/forum/thread/1139), Przemek Chojecki
reformulated the problem as a 2-fold covering problem on 28 January 2026
([post](https://www.erdosproblems.com/forum/thread/1139#post-3873)), and comments by Chojecki and
Terence Tao related it to Erdős–Rankin and Maynard / Ford–Green–Konyagin–Tao prime-gap methods
and to Problem #689; Woett surveyed the literature. gavinsherry posted covering criteria on
29 April 2026 ([gist](https://gist.github.com/gavinsherry/59208407035b37acc83b4165305a88b5)).
Liam Price posted a proof produced with GPT Pro on 19 June 2026, using Green–Tao's theorem on
linear equations in primes through a hypergraph covering, and submitted it as a
[proof claim](https://www.erdosproblems.com/forum/thread/1139/proof-claims) on 15 July 2026;
Nat Sothanaphan reported a screening that found a typo, and we know of no verification of it.
Linmiao Xu posted a Lean proof on 5 October 2026 conditional on a hypothesis standing in for the
Green–Tao theorem. The Lean proof here was archived on Zenodo on 15 November 2026
([10.5281/zenodo.24241059](https://doi.org/10.5281/zenodo.24241059)) and is credited to Logan
Eberwein by
[Erdős Problem a Day](https://erdosproblemaday.com/day/1139-eberwein-lean-proof-rebuilt).
Bruce Lee registered a Lean proof on Palomar on 24 November 2026
([entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-24-000011)); it follows a
third route, neither Price's nor this one.
