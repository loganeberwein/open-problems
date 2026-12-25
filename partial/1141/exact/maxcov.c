// maxcov L p1 p2 ... : maximum number of points of {0,...,L-1} (L<=128) that can be covered
// by choosing ONE residue class modulo each listed prime. Exact branch and bound.
// Prints the maximum. Used to certify: for every choice of residues, at least L - maxcov points survive.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int L, np, P[64];
static u128 MASK[64][128];
static int best;
static int pc(u128 x){ return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x>>64)); }
static void dfs(int i, u128 cov, int c){
  if (c > best) best = c;
  if (i == np) return;
  u128 unc = ~cov; if (L < 128) unc &= (((u128)1) << L) - 1;
  // optimistic bound: each remaining prime adds its best single gain on the current uncovered set
  int bound = c;
  for (int t = i; t < np; t++){ int g = 0; for (int r = 0; r < P[t] && r < L; r++){ int h = pc(MASK[t][r] & unc); if (h > g) g = h; } bound += g; }
  if (bound <= best) return;
  int p = P[i];
  for (int r = 0; r < p && r < L; r++){
    u128 nc = cov | MASK[i][r];
    dfs(i+1, nc, pc(nc));
  }
  if (p >= L) dfs(i+1, cov, c);
}
int main(int argc, char** argv){
  L = atoi(argv[1]); np = argc - 2;
  for (int i = 0; i < np; i++) P[i] = atoi(argv[i+2]);
  for (int i = 0; i < np; i++) for (int r = 0; r < 128; r++){ u128 m = 0; for (int j = r; j < L; j += P[i]) m |= ((u128)1) << j; MASK[i][r] = m; }
  best = 0; dfs(0, 0, 0);
  printf("%d\n", best);
  return 0;
}
