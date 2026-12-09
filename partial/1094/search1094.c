// Erdős #1094: find all (n,k) with kmin<=k<=kmax, 2k<=n<=N(k) and lpf(C(n,k)) > max(n/k, k).
// Kummer: prime p does not divide C(n,k) iff every base-p digit of k is <= the matching digit of n.
// An exception needs this for every prime p <= max(floor(n/k), k). We enumerate only n whose binary
// digits dominate k ((n & k) == k), then test p = 3, 5, 7, ... in increasing order (primes by
// deterministic Miller-Rabin), stopping at the first prime that divides C(n,k).
// N(k) = min(NMAX, k! + k): for n >= k^2 every exception has n <= k! + k - 1 (see README), and for
// n < k^2 the bound n <= NMAX covers everything when NMAX >= k^2.
// Build: gcc -O3 -fopenmp -o search1094 search1094.c   Run: ./search1094 kmin kmax NMAX
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static uint64_t mulmod(uint64_t a,uint64_t b,uint64_t m){return (u128)a*b%m;}
static uint64_t powmod(uint64_t a,uint64_t e,uint64_t m){uint64_t r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(uint64_t n){ if(n<2)return 0; static const uint64_t sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  uint64_t d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ uint64_t x=powmod(sp[i],d,n); if(x==1||x==n-1) continue; int ok=0;
    for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; } return 1; }
static int nodiv(uint64_t n,uint64_t k,uint64_t p){ // 1 if p does not divide C(n,k)
  while(k){ if(k%p > n%p) return 0; k/=p; n/=p; } return 1; }
static unsigned char *comp; static const uint64_t TAB=100000000ULL;
static int isp(uint64_t p){ return p<TAB ? !comp[p] : isprime(p); }
int main(int argc,char**argv){
  comp=calloc(TAB,1); comp[0]=comp[1]=1; for(uint64_t i=2;i*i<TAB;i++) if(!comp[i]) for(uint64_t j=i*i;j<TAB;j+=i) comp[j]=1;
  uint64_t kmin=atoll(argv[1]),kmax=atoll(argv[2]),NMAX=atoll(argv[3]);
  #pragma omp parallel for schedule(dynamic,1)
  for(uint64_t k=kmin;k<=kmax;k++){
    uint64_t N=NMAX; u128 f=1; for(uint64_t i=2;i<=k;i++){ f*=i; if(f>NMAX) break; }
    if(f+k-1 < N) N=(uint64_t)(f+k-1); if(N<(uint64_t)k*k) N=((uint64_t)k*k<NMAX?(uint64_t)k*k:NMAX); // always cover n<k^2
    uint64_t cnt=0;
    for(uint64_t n=((2*k-1)|k); n<=N; n=((n|k)+1)|k){
      if(n<2*k) continue; cnt++;
      uint64_t lim = n/k > k ? n/k : k; int exc=1;
      for(uint64_t p=3;p<=lim;p+=2){ if(!isp(p)) continue; if(!nodiv(n,k,p)){exc=0;break;} }
      if(exc){
        #pragma omp critical
        { printf("EXCEPTION n=%llu k=%llu\n",(unsigned long long)n,(unsigned long long)k); fflush(stdout);} }
    }
    #pragma omp critical
    { fprintf(stderr,"k=%llu done: n<=%llu, %llu binary-dominating n tested\n",(unsigned long long)k,(unsigned long long)N,(unsigned long long)cnt); }
  }
  return 0; }
