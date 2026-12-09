// Erdős #1094, region n >= 2k^2, via the anchor lemma (see README): every exception with n >= k^2
// has a block element x = n - i that is divisible by k AND divides k!. So for each k we enumerate
// every divisor x of k! with k | x, and every n = x + j (0 <= j < k) with n >= 2k^2, and test it.
// Filter: every prime q in (k, 2k] is <= n/k (as n >= 2k^2), so an exception needs n mod q >= k.
// Survivors get the full test: Kummer digit domination for all p <= k, then n mod p >= k for primes
// p = k+1 .. floor(n/k), stopping at the first failure.
// Exact 128-bit arithmetic: valid while k! < 2^128, i.e. k <= 34.
// Build: gcc -O3 -fopenmp -o divisors1094 divisors1094.c   Run: ./divisors1094 kmin kmax
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static int isprime_small(uint64_t n){ if(n<2) return 0; for(uint64_t d=2;d*d<=n;d++) if(n%d==0) return 0; return 1; }
static int P[40],E[40],L[40],np; static uint64_t K; static int Q[40],nq;
static unsigned long long leaves,cands,surv;
static unsigned char *comp; static const uint64_t TAB=200000000ULL;
static void pr128(u128 x,char*buf){ char t[64];int i=0; if(!x){buf[0]='0';buf[1]=0;return;} while(x){t[i++]='0'+(int)(x%10);x/=10;} for(int j=0;j<i;j++) buf[j]=t[i-1-j]; buf[i]=0; }
static int nodiv(u128 n,uint64_t k,uint64_t p){ while(k){ if(k%p > (uint64_t)(n%p)) return 0; k/=p; n/=p; } return 1; }
static void full(u128 n){
  for(int i=0;i<np;i++) if(!nodiv(n,K,P[i])) return;
  u128 lim=n/K; uint64_t p=K+1;
  for(;(u128)p<=lim && p<TAB;p++){ if(comp[p]) continue; if((uint64_t)(n%p) < K) return; }
  char b[64]; pr128(n,b);
  #pragma omp critical
  { if((u128)p>lim) printf("EXCEPTION n=%s k=%llu\n",b,(unsigned long long)K); else printf("UNDECIDED n=%s k=%llu (no prime <= %llu divides C(n,k))\n",b,(unsigned long long)K,(unsigned long long)TAB); fflush(stdout);} }
static void dfs(int i,u128 x){
  if(i==np){ leaves++;
    for(uint64_t j=0;j<K;j++){ u128 n=x+j; if(n<(u128)2*K*K) continue;
      int ok=1; for(int t=0;t<nq;t++){ if((uint64_t)(n%Q[t])<K){ok=0;break;} }
      cands++; if(ok){ surv++; full(n);} }
    return; }
  u128 y=x; for(int e=0;e<L[i];e++) y*=P[i];
  for(int e=L[i];e<=E[i];e++){ dfs(i+1,y); y*=P[i]; } }
int main(int argc,char**argv){
  comp=calloc(TAB,1); comp[0]=comp[1]=1; for(uint64_t i=2;i*i<TAB;i++) if(!comp[i]) for(uint64_t j=i*i;j<TAB;j+=i) comp[j]=1;
  int kmin=atoi(argv[1]),kmax=atoi(argv[2]);
  for(K=kmin;K<=(uint64_t)kmax;K++){
    np=0; for(int p=2;p<=(int)K;p++) if(isprime_small(p)){ int e=0; for(uint64_t q=p;q<=K;q*=p) e+=K/q; int l=0; uint64_t kk=K; while(kk%p==0){kk/=p;l++;}
      P[np]=p;E[np]=e;L[np]=l;np++; }
    nq=0; for(int q=K+1;q<=2*(int)K;q++) if(isprime_small(q)) Q[nq++]=q;
    leaves=cands=surv=0; dfs(0,1);
    fprintf(stderr,"k=%llu: divisors of k! divisible by k = %llu, n tested = %llu, passed (k,2k] filter = %llu\n",(unsigned long long)K,leaves,cands,surv);
  }
  return 0; }
