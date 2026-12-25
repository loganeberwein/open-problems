# Green–Harper conjecture (composite numbers in A + B) — barrier map

**Problem** (Green–Harper, *Inverse questions for the large sieve*, [arXiv:1311.6176](https://arxiv.org/abs/1311.6176), Conjecture 1.9). For every δ > 0 and large X, any sets A, B ⊂ [X] with |A|, |B| ≥ X^δ have a composite number in A + B. Green and Harper write that they cannot prove this for any δ ≤ 1/2. **Prize:** none.

**Why it is here.** It came up as the blocking problem for one route on Erdős #461 (see `../461`): bounding pairs A, B whose sums are all prime. That route needed far more than this conjecture (sets of size about C·log N, which is Hardy–Littlewood strength), so the route was abandoned. The barrier map below is recorded so nobody repeats it.

**Status** (as of 2026-11-25): open below the large-sieve exponent 1/2.
- Proven: it holds when |A|·|B| ≫ N (large sieve).
- Expected truth: all sums prime is possible only for sets of size about log N / log log N (Elsholtz's construction gives that lower bound).
- Three sets: Shao proved that A₁ + A₂ + A₃ contains a composite once all |A_i| ≥ N^{1/3 − c}, beating the larger-sieve exponent ([arXiv:1404.6022](https://arxiv.org/abs/1404.6022)).
- Newest related work: Croot–Mao–Pohoata–Yip (2026, [arXiv:2607.15311](https://arxiv.org/abs/2607.15311)) prove a sharp inverse theorem for sets of size ≍ √N occupying at most p/2 + O(1) classes mod small primes: such a set has at least exp(c√(log N)/log log N) elements on one quadratic m ± x², and this scale is optimal. It uses only small primes, so it does not reach the pair version at primes up to N^{1/4}.
- Weakest open version: two sets of size N^{1/2 − c}, for one fixed c > 0, cannot have all sums prime.

Labels follow the repository convention: [Proved], [Reduction], [Computed], [Heuristic], [Conjecture].

## Results here

1. **[Reduction]** *Root.* Near √N the root is the pair inverse large sieve (Green–Harper Conjecture 1.5): if A and B together occupy at most p + 1 classes mod each prime, then one of them is small or both lie mostly on quadratics. For sets on quadratics, Green–Harper already prove unconditionally that if A + B has no composite then min(|A|, |B|) ≪ X^{1/3}. So structure plus their quadratic lemma would settle the √N regime.
2. **[Proved]** *Barrier 1: count-only sieves stop at √N.* Any method using only how many classes A and B occupy mod each prime (Montgomery's large sieve, Gallagher's larger sieve) cannot go below √N. Fake object: A = B = the squares up to N, which occupy (p + 1)/2 classes mod every odd prime and have size √N. (Squares plus squares do hit multiples of p ≡ 1 mod 4, so the fake satisfies the class counts but not the real condition; it certifies exactly the count-only class.) The spectral / expander-mixing form of the argument hits the same wall: a set of density 1/log N has a Fourier coefficient of size about √(N/log N) by Parseval.
3. **[Heuristic]** *Barrier 2: sieve dimension at the log scale.* Replacing "prime" by "no prime factor below N^{1/(Cs)}" cannot be detected by an upper-bound sieve of dimension s, so sets of size s ≈ C·log N are out of reach of sieves of level up to N.
4. **[Proved, citing Pollack]** *Toy lemma (squares cannot be one side).* Let A be the squares x² of odd x in (√N/2, √N], about √N/4 elements. For large N, no b ≤ N makes every a + b prime.
   - Every a is odd, so b must be even.
   - For each odd prime p ≤ √N/4 the odd x in range cover every residue mod p, so A mod p contains 0 and every square. Since a + b > p, p divides no sum; so p ∤ b and −b is a non-residue mod p.
   - Then the quadratic character of Q(√−b) equals −1 at every odd prime up to √N/4.
   - Pollack's variant of the Linnik–Vinogradov method ([arXiv:1508.05035](https://arxiv.org/abs/1508.05035), Theorem 1.3) gives an odd prime up to N^{1/4+ε} where that character is +1. Contradiction.

   The first version used all squares and was trivially true by parity (x² + b takes both parities); an independent referee caught this, and the lemma was restricted to odd x. The citation was checked only through a summary, and its constant is ineffective. This lemma is a special case of Green–Harper's quadratic lemma, so it is known; it confirms that the supplier kills quadratic fakes and does not move the exponent.

## Solved worlds and what each proof leans on

| World | Status | Load-bearing object |
|---|---|---|
| Random set of density 1/log N | Largest all-prime pair about log N | Independence (first moment) |
| Three sets (Shao) | Solved below N^{1/3} | A₁ + A₂ is large mod p, so A₃ must dodge many classes |
| Pairs on quadratics (Green–Harper Lemma 7.1) | min ≪ X^{1/3} | Legendre-symbol conditions at primes ≡ 1 mod 8, plus a Linnik-type prime count |
| One set of fixed size k | Selberg's sieve | Fixed sieve dimension |
| F_p, sums in quadratic residues | Not solved | Stepanov's auxiliary polynomial gains only a constant factor |
| F_{p²} | √q is the truth | The subfield F_p, which is a clique |

Hanson–Petridis bound the Paley-graph clique number by √(p/2) + 1, still √p-scale and only in prime fields. [Heuristic] In F_{p²} the subfield makes √q exact, so any power saving over ℤ must use the absence of a half-size substructure; the integer near-substitute is the squares, the large sieve's extremal example.

## Missing primitive

[Conjecture] For a pair A, B of size at least N^{1/2 − c} with all sums free of prime factors up to N^{1/4}: either (i) both sets lie mostly on quadratics, or (ii) one set occupies at most (1/2 − ε)p classes mod p for almost all primes p up to N^{1/2 − ε}. Case (ii) gives a power saving by Gallagher's larger sieve; case (i) is killed by the quadratic lemma. This is Conjecture 1.5 in usable form. It must fail for the counts-only fake (squares) and must not hold in F_{p²}.

**Single best next step.** A pair version of the Croot–Mao–Pohoata–Yip weighted-entropy inverse theorem using primes up to N^{1/4}: if every sum is free of prime factors up to N^{1/4} and both sets have size at least N^{1/2 − c}, then N^{1/2 − 2c} elements lie on one quadratic. No proof strategy is known for it.

## AI use

The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
