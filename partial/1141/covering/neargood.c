// neargood N : for even non-square n < N with n-1 prime, count coprime k (k^2<n) with n-k^2 not prime.
// Prints n with count 0 (good) or 1 (near-good) together with the bad k.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t gcdu(uint64_t a,uint64_t b){while(b){uint64_t t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10);
  uint8_t*comp=calloc(N+1,1); comp[0]=comp[1]=1;
  for(uint64_t i=2;i*i<=N;i++) if(!comp[i]) for(uint64_t j=i*i;j<=N;j+=i) comp[j]=1;
  for(uint64_t n=4;n<N;n+=2){
    if(comp[n-1]) continue;
    uint64_t r=1; while((r+1)*(r+1)<=n) r++; if(r*r==n) continue;
    int bad=0; uint64_t badk=0;
    for(uint64_t k=3;k*k<n;k+=2){ if(gcdu(k,n)!=1) continue; if(comp[n-k*k]){ bad++; badk=k; if(bad>1) break; } }
    if(bad<=1) printf("%llu %d %llu\n",(unsigned long long)n,bad,(unsigned long long)badk);
  }
}
