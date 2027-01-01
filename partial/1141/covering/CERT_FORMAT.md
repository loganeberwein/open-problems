# Covering certificate for even n in [4169, 1,499,758,878)

Regenerate the full data with `gcc -O3 -o tree tree.c && mkdir cert && ./tree 1499758878 cert 100000`. That takes 8 s and writes 159 chunks of 10^5 lines (264 MB); `chunk_sha256.txt` pins the output.

Line types, in depth-first order. M_j = 2·3·5·…·p_j with p_1..p_8 = 3,5,7,11,13,17,19,23.
- `C j c k p`: the class c mod M_j (c even) is killed. Here p is an odd prime dividing M_j, k ≤ 63 is odd with all prime factors dividing M_j, c ≡ k² (mod p) and gcd(k, c) = 1. Every n ≡ c (mod M_j) with n ≥ 4169 > k² + p then has gcd(k, n) = 1, k² < n, p | n − k² and n − k² > p, so n is not good.
- `L j c`: the class c mod M_j is live. Its p_{j+1} children c + t·M_j follow (for j < 8), or its members n < N_T (for j = 8).
- `N n k d`: a single n with gcd(k, n) = 1, k² < n, d | n − k² and 1 < d < n − k².

Totals: 1,455,913 `C`, 1,997,502 `L`, 12,400,997 `N`. Of the `N` lines, 1693 need more than the cheap rule set (odd k ≤ 63, prime p ≤ 199); they are listed in `uncovered_certs.txt` as `n k d`.

For Lean, the walk over children should be generated inside Lean from (c, j), with the data supplying only the witnesses (k, p) or (k, d) in order, so completeness is not trusted to the data. Records are packed 100 per Nat literal with 32-bit fields (see `lean_bench/`). Tuple list literals time out in the elaborator.

Kernel timing (Lean 4.24.0, `decide +kernel`, one core, 10^4 checks): `N` checks 3.55 s, `C` checks 2.63 s, elaboration of the data 0.67 s. The deliberately corrupted file `p_bad.lean` is rejected. Projected total: about 4.7·10^3 s of kernel time, about 30 s per chunk, and the chunks are independent.
