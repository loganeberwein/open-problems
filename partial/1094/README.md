# Erdős Problem #1094 — partial results

**Problem** ([erdosproblems.com/1094](https://www.erdosproblems.com/1094)). For n ≥ 2k, is the smallest prime factor of the binomial coefficient C(n, k) at most max(n/k, k), with only finitely many exceptions? Fourteen exceptions are known: (n, k) = (7,3), (13,4), (14,4), (23,5), (62,6), (44,8), (46,10), (47,10), (74,10), (94,10), (95,10), (47,11), (241,16), (284,28) (Erdős–Lacampagne–Selfridge 1988). **Prize:** none. The formal statement `Erdos1094.erdos_1094` (finiteness of {(n,k) : 0 < k, 2k ≤ n, minFac C(n,k) > max(n/k, k)}, google-deepmind/formal-conjectures) uses floor division n/k; for a prime p, p > ⌊n/k⌋ iff p > n/k, so it matches the problem. It is a live conjectures.io bounty target.

**Status of the problem** (as of 2026-11-25): open. Erdős observed that for each fixed k the bound holds once n is large enough. Selfridge conjectured the n/k bound for n ≥ k² − 1 except C(62,6). Erdős–Lacampagne–Selfridge (1993) listed all good binomial coefficients (least prime factor > k) of positive deficiency with k ≤ 101; every exception with n ≥ k² is of that type (item 2). The weakest open version is the finiteness of exceptions in the regime where both n and k are large.

## Results here

1. **[Proved]** *Kummer test.* A prime p does not divide C(n,k) iff every base-p digit of k is at most the matching digit of n; for p > k this reads n mod p ≥ k.
2. **[Proved]** *Anchor lemma* (Erdős's observation, made explicit). Suppose n ≥ k² and lpf(C(n,k)) > max(n/k, k). Write each of n−k+1, …, n as (k-smooth part s_i) × (rest r_i). Then:
   - (a) the s_i multiply to exactly k!, since no prime ≤ k divides C(n,k);
   - (b) every prime factor of r_i exceeds n/k, since a prime in (k, n/k] dividing a block element would divide C(n,k); two such primes multiply to more than (n/k)² ≥ n, so r_i is 1 or a single prime;
   - (c) the block element x divisible by k has r = 1, since otherwise its smooth part would be below n/(n/k) = k yet divisible by k.

   Hence x is k-smooth, k | x, x divides k!, and n ≤ k! + k − 1. In particular, for each fixed k only finitely many n can be exceptions, with an explicit bound. Refereed step by step by an independent agent; a variant of the search with the threshold lowered to n ≥ k² finds exactly C(62,6) for k ≤ 12, the only known exception with n ≥ k².
3. **[Computed]** *Complete list for k ≤ 46: the 14 known exceptions and no others (all n ≥ 2k).* Three exhaustive searches, combined:
   - n < 2k² (and, for k ≤ 14, all n up to the lemma's bound k! + k − 1): `search1094.c` enumerates only n whose binary digits dominate k's, then tests odd primes in increasing order up to max(⌊n/k⌋, k). Run to n ≤ 10⁹ for k ≤ 63, to n ≤ 10⁶ for k ≤ 15, and to the full bound k! + k − 1 for k ≤ 14 (8.7·10¹⁰ for k = 14).
   - n ≥ 2k²: by item 2 every exception is x + j with x a divisor of k! divisible by k and 0 ≤ j < k. `divisors1094.c` (128-bit, k ≤ 34) and `divisors1094_big.c` (256-bit, k ≤ 57) enumerate every such divisor (6.8·10⁸ of them at k = 45), filter by the primes in (k, 2k] (all ≤ n/k when n ≥ 2k²), and fully test the survivors. No exception, and no undecided case, for k ≤ 46.
   - Cross-checks: brute-force factorisation for n ≤ 600 gives exactly the 14; an independent referee's Python check over all k ≤ 52 and 2k ≤ n < 2k² gives exactly the 14; the 128-bit and 256-bit programs give identical counts for k = 25..34.
4. **[Computed]** *No exception with 64 ≤ k ≤ 1000 and n ≤ 10⁷, or with 16 ≤ k ≤ 63 and n ≤ 10⁹,* other than (241,16) and (284,28). For k ≤ 1000 this covers the whole range n < k², where an exception would be a good binomial coefficient with n < k².

## Kernel card

1. **Kernel, in plain terms.** For k > 46, show there is no exception. By item 2 this splits into two statements:
   - (A) For n < k²: no C(n,k) with n < k² has all its prime factors above k. This is the statement g(k) > k² about the threshold g(k) of Erdős problem #1095. ELS proved g(k) > c·k²/log k, just short of k², and Konyagin proved g(k) ≥ exp(c·(log k)²) for large k, which settles (A) for all k beyond an explicit-in-principle k₀ if his constant is made effective.
   - (B) For n ≥ k²: no block of k consecutive integers containing a divisor x of k! with k | x, whose other members are each (k-smooth part < k) × (one prime > n/k), with smooth parts multiplying to k!.
   [Likely] This is a real shrink. Regime (A) reduces to making a known theorem effective (cost wall). Regime (B) reduces to a structured finite search per k whose candidate count grows like the number of divisors of k! (exp(c·k/log k)), so for each k it is finite, but uniformity in k is missing. The kernel is core (original ⇒ kernel) and equivalent to the original.
2. **Missing primitive.** For (B): a uniform reason why, around a divisor x of k! (with k | x), the k − 1 neighbours cannot all be "(small) × (one large prime)" with exactly the right p-adic valuations at every p ≤ k. Each neighbour being "small × prime" is a prime-k-tuple-like event, heuristically rare, so the expected number of exceptions with k > 46 is tiny. But proving zero needs an upper-bound sieve that gives exactly zero, which sieves never do; it needs exact information. ELS93's bound n ≪ 2^k·√k for positive-deficiency good binomials, made explicit, would cut the search from k! to about 2^k and might make (B) a finite computation up to some k₁, leaving only large k.
3. **Required ingredients.** Multiplicative: the factorisations of k consecutive integers (k-smooth parts and one large prime each). Additive: the block structure (consecutiveness) and Kummer's digit conditions. They interact in the anchor x | k! and the exact valuation budget Σ v_p = v_p(k!).
4. **Suppliers.**
   - (a) Konyagin's g(k) bound, made effective: closes (A). Cost: tracking constants in a published argument.
   - (b) An explicit form of ELS93's 2^k·√k bound: shrinks (B)'s search per k from k! to about 2^k, which with the divisor method could push the complete verification well beyond k = 46.
   - (c) A uniform no-zero sieve argument for (B): no known method; it is a parity-type wall.

   Cheap test: item 3 shows the divisor-anchored search costs about 2× per unit of k near k = 45 (6.8·10⁸ divisors at k = 45). That is feasible to about k = 55 with 256-bit arithmetic, so (b) is what would move the frontier substantially.
5. **Dial.** K, the largest k for which the exception list is proved complete: today 46 here. The theorem needs K = ∞, which (A) handles for k ≥ k₀ via effective Konyagin and which (B) needs a uniform argument for.

## Routes tried and why they failed
- Direct search over n for each k — cost grows like k!; replaced by the divisor-anchored search (item 3), which is exponentially cheaper but still grows with k.
- Reduction to Erdős #1093 (finiteness of good binomials with positive deficiency) — wrong: #1093 expects infinitely many with deficiency 1 (the site lists 58 below n = 10⁵), so that hypothesis is likely false and the reduction is vacuous. Caught by the referee.

## Code
- `search1094.c`: exhaustive search over n. Build `gcc -O3 -fopenmp -o search1094 search1094.c`; run `./search1094 kmin kmax NMAX`. Runs used: k ≤ 14 to the full bound k! + k − 1, k ≤ 15 to n ≤ 10⁶, 16 ≤ k ≤ 63 to n ≤ 10⁹, 64 ≤ k ≤ 1000 to n ≤ 10⁷.
- `divisors1094.c` (k ≤ 34) and `divisors1094_big.c` (k ≤ 57): divisor-anchored search for n ≥ 2k².
- `brute.py`: sympy brute force for n ≤ 600.

The run logs from the original session were not preserved. The sources here were recovered from the session record and recompiled on 2026-12-09; `./search1094 1 40 100000` reproduces exactly the 14 known exceptions.

## AI use
Claude (Anthropic) was used as a tool for the mathematics, computation and adversarial review (a separate Claude instance refereed items 1–4 and caught a wrong reduction to #1093, now removed); it is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
