// Same search as divisors1094.c but with 256-bit fixed-width integers (valid while k! < 2^256,
// i.e. k <= 57) and two speed-ups: the window of j allowed by the smallest prime q1 in (k, 2k] is
// computed from x mod q1 directly, and the outer loop over the exponent of 2 runs in parallel.
// Build: gcc -O3 -fopenmp -o divisors1094_big divisors1094_big.c   Run: ./divisors1094_big kmin kmax
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t w[4]; } U;   // little-endian limbs
static void mulsm(U*a,uint64_t m){ u128 c=0; for(int i=0;i<4;i++){ c+=(u128)a->w[i]*m; a->w[i]=(uint64_t)c; c>>=64; } if(c){fprintf(stderr,"overflow\n");exit(1);} }
static void addsm(U*a,uint64_t m){ u128 c=m; for(int i=0;i<4&&c;i++){ c+=a->w[i]; a->w[i]=(uint64_t)c; c>>=64; } }
static uint64_t modsm(const U*a,uint64_t m){ u128 r=0; for(int i=3;i>=0;i--){ r=((r<<64)|a->w[i])%m; } return (uint64_t)r; }
static uint64_t divsm(U*a,uint64_t m){ u128 r=0; for(int i=3;i>=0;i--){ u128 cur=(r<<64)|a->w[i]; a->w[i]=(uint64_t)(cur/m); r=cur%m; } return (uint64_t)r; }
static int iszero(const U*a){ return !(a->w[0]|a->w[1]|a->w[2]|a->w[3]); }
static int gt64(const U*a,uint64_t v){ return a->w[1]||a->w[2]||a->w[3]||a->w[0]>v; }
static void tostr(U a,char*buf){ char t[100];int i=0; if(iszero(&a)){strcpy(buf,"0");return;} while(!iszero(&a)) t[i++]='0'+(int)divsm(&a,10); for(int j=0;j<i;j++) buf[j]=t[i-1-j]; buf[i]=0; }
static int isprime_small(uint64_t n){ if(n<2) return 0; for(uint64_t d=2;d*d<=n;d++) if(n%d==0) return 0; return 1; }
static int P[60],E[60],L[60],np,Q[60],nq; static uint64_t K;
static unsigned char *comp; static const uint64_t TAB=200000000ULL;
static int nodiv(U n,uint64_t k,uint64_t p){ while(k){ uint64_t d=divsm(&n,p); if(k%p>d) return 0; k/=p; } return 1; }
static void full(U n){
  for(int i=0;i<np;i++) if(!nodiv(n,K,P[i])) return;
  U lim=n; divsm(&lim,K); uint64_t p=K+1;
  for(; p<TAB && gt64(&lim,p-1); p++){ if(comp[p]) continue; if(modsm(&n,p)<K) return; }
  char b[100]; tostr(n,b);
  #pragma omp critical
  { if(!gt64(&lim,p-1)) printf("EXCEPTION n=%s k=%llu\n",b,(unsigned long long)K); else printf("UNDECIDED n=%s k=%llu (no prime <= %llu divides C(n,k))\n",b,(unsigned long long)K,(unsigned long long)TAB); fflush(stdout);} }
static unsigned long long leaves,surv;
static void dfs(int i,U x,unsigned long long*lv,unsigned long long*sv){
  if(i==np){ (*lv)++;
    uint64_t q1=Q[0], r=modsm(&x,q1);
    for(uint64_t j=0;j<K;j++){ if((r+j)%q1<K) continue;
      U n=x; addsm(&n,j); if(!gt64(&n,2*K*K-1)) continue;
      int ok=1; for(int t=1;t<nq;t++){ if(modsm(&n,Q[t])<K){ok=0;break;} }
      if(ok){ (*sv)++; full(n);} }
    return; }
  U y=x; for(int e=0;e<L[i];e++) mulsm(&y,P[i]);
  for(int e=L[i];e<=E[i];e++){ dfs(i+1,y,lv,sv); if(e<E[i]) mulsm(&y,P[i]); } }
int main(int argc,char**argv){
  comp=calloc(TAB,1); comp[0]=comp[1]=1; for(uint64_t i=2;i*i<TAB;i++) if(!comp[i]) for(uint64_t j=i*i;j<TAB;j+=i) comp[j]=1;
  int kmin=atoi(argv[1]),kmax=atoi(argv[2]);
  for(K=kmin;K<=(uint64_t)kmax;K++){
    np=0; for(int p=2;p<=(int)K;p++) if(isprime_small(p)){ int e=0; for(uint64_t q=p;q<=K;q*=p) e+=K/q; int l=0; uint64_t kk=K; while(kk%p==0){kk/=p;l++;}
      P[np]=p;E[np]=e;L[np]=l;np++; }
    nq=0; for(int q=K+1;q<=2*(int)K;q++) if(isprime_small(q)) Q[nq++]=q;
    leaves=surv=0;
    // parallel over the exponent of 2 (P[0] = 2)
    #pragma omp parallel for schedule(dynamic,1) reduction(+:leaves,surv)
    for(int e2=L[0]; e2<=E[0]; e2++){ U x; memset(&x,0,sizeof x); x.w[0]=1; for(int e=0;e<e2;e++) mulsm(&x,2);
      unsigned long long lv=0,sv=0; dfs(1,x,&lv,&sv); leaves+=lv; surv+=sv; }
    fprintf(stderr,"k=%llu: divisors of k! divisible by k = %llu, passed (k,2k] filter = %llu\n",(unsigned long long)K,leaves,surv); fflush(stderr);
  }
  return 0; }
