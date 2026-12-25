// kill N0 N1 : for even non-square n in [N0,N1), kill level L(n) = min over rules (k,p) applicable to n of
// max(idx(p), idx(gpf(k))), where a rule applies if k odd, k<=K0, k*k<n, gcd(k,n)=1, p odd prime <= PMAX,
// p | n-k^2 and n-k^2 > p.  idx(3)=1, idx(5)=2, ...  L=255 if no rule applies.
// Prints histogram of L, and for each level j<=8 the count of alive n (L>j) below M_j = 2*3*...*p_j.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#define K0 63
#define NP 46
static int P[NP]; static int kidx[K0+1]; static int nk; static int ks[64];
static uint64_t gcdu(uint64_t a,uint64_t b){while(b){uint64_t t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  uint64_t N0=strtoull(argv[1],0,10), N1=strtoull(argv[2],0,10);
  int c=0; for(int q=3;c<NP;q+=2){int pr=1;for(int d=3;d*d<=q;d+=2)if(q%d==0){pr=0;break;} if(pr)P[c++]=q;}
  for(int k=1;k<=K0;k+=2){ int g=0; for(int i=0;i<NP;i++) if(k%P[i]==0) g=i+1; kidx[k]=g; ks[nk++]=k; }
  uint64_t M[9]; M[0]=2; for(int j=1;j<=8;j++) M[j]=M[j-1]*P[j-1];
  uint64_t hist[256]={0}, alive_small[9]={0};
  for(uint64_t n=(N0+1)&~1ULL; n<N1; n+=2){
    uint64_t r=(uint64_t)sqrtl((long double)n); while(r*r>n)r--; while((r+1)*(r+1)<=n)r++;
    if(r*r==n) continue;
    int L=255;
    for(int t=0;t<nk;t++){
      int k=ks[t]; if((uint64_t)k*k>=n) break;
      if(kidx[k]>=L) continue;
      if(k>1 && gcdu(n,k)!=1) continue;
      uint64_t v=n-(uint64_t)k*k;
      int lim = L-1 < NP ? L-1 : NP;   // only primes with idx < L can improve
      for(int i=0;i<lim;i++){ int p=P[i]; if(v%p==0 && v>(uint64_t)p){ int lv = (i+1)>kidx[k]?(i+1):kidx[k]; if(lv<L)L=lv; break; } }
      if(L<=1) break;
    }
    hist[L]++;
    for(int j=1;j<=8;j++) if(n<M[j] && L>j) alive_small[j]++;
  }
  for(int i=0;i<256;i++) if(hist[i]) printf("H %d %llu\n",i,(unsigned long long)hist[i]);
  for(int j=1;j<=8;j++) printf("S %d %llu\n",j,(unsigned long long)alive_small[j]);
  return 0;
}
