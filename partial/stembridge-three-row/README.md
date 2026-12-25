# Stembridge immanant positivity: three-row experiments (partial)

The question studied: for a character-like functional attached to a shape λ, is its value
nonnegative on every product `π` of the simple elements `x_{i,i+1} = 1 + s_i`? Positivity is
read as an injection from "odd" configurations into "even" ones.

## Status

| Item | Status |
|---|---|
| Explicit injection for λ = (kb, b, …, b) | [Proved] Written proof in [`../three-threads`](../three-threads/) (paper, Theorem 1.9, which also covers two-row λ); not formalized. Positivity for this family was already known (Pylyavskyy, arXiv:2611.29860; McNulty, arXiv:2610.41555). |
| Drift identity (value = free configurations + sum of orbit drifts), all shapes | Proof claimed; checked numerically by `orb.cpp` on random words. |
| **Conjecture:** every orbit drift is nonnegative | **Open.** No negative drift seen in the runs below. |
| First-meeting toggle is injective for all λ | **False.** Smallest failure: λ = (2,2,1), π = x23 x12 x34 x45 (34 even, 32 odd configurations, 2 collisions). |

Nothing here is formalized or refereed. The programs are evidence, not proof.

## Programs

| File | What it does |
|---|---|
| `kl.cpp` | Evaluates the functional on the Kazhdan–Lusztig basis elements `C'_w(1)` for all `w` in S_n, three-part λ. Argument: `n`. |
| `inj.cpp` | Tests the first-meeting toggle for injectivity on random words. Arguments: `n L trials seed λ...`. |
| `ch.cpp` | Right/left alternating-path matching. Arguments: `L trials seed λ...` (environment `W` fixes the word, `ALL` runs all words). |
| `orb.cpp` | Orbits of the two total involutions and the drift of each orbit. Same arguments as `ch.cpp`. |

## Building

The sources assume a 64-bit `long` (Linux, macOS):

```
g++ -O2 -std=c++17 kl.cpp -o kl
```

On Windows `long` is 32 bits and `kl` prints a meaningless `min` value; replace `long` with
`long long` (and `%ld` with `%lld`) first. The results below were produced that way.

## Runs (2026-12-23)

- `kl`: n = 4, 5, 6: minimum 0, no negative value, for all three-part λ.
- `inj 5 4 3000 1 2 2 1`: collisions found; none for words of length at most 3 (checked
  exhaustively for λ = (2,2,1) and (3,1,1)).
- `ch 6 2000 1 4 1 1`: no right-bad configuration, no failure.
- `orb 6 2000 1 4 1 1` and `orb 6 2000 1 2 2 1`: no negative drift, no mismatch in the drift
  identity (λ = (2,2,1) has non-monotone orbits, so monotonicity is not the reason).

AI use: The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein.
