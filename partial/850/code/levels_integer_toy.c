#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static uint32_t *spf; 
static u64 rad(u64 n){u64 r=1;while(n>1){u64 p=spf[n];r*=p;while(n%p==0)n/=p;}return r;}
static u64 mix(u64 a,u64 b){u64 h=a*0x9E3779B97F4A7C15ULL ^ (b+0x632BE59BD9B4E019ULL+(a<<6)+(a>>2));h^=h>>31;h*=0xBF58476D1CE4E5B9ULL;h^=h>>29;return h;}
int cmp(const void*x,const void*y){u64 a=*(u64*)x,b=*(u64*)y;return a<b?-1:a>b;}
int main(int c,char**v){u64 N=atoll(v[1]);spf=calloc(N+3,4);
 for(u64 i=2;i<=N+2;i++) if(!spf[i]) for(u64 j=i;j<=N+2;j+=i) if(!spf[j]) spf[j]=i;
 // store (hash<<0) with index in low bits: use separate arrays via packing: hash high 36 bits, a low 28? N up to 2e8 needs 28 bits
 u64 *H=malloc(sizeof(u64)*(N+1)); u64 m=0;
 for(u64 a=3;a<=N;a++){u64 h=mix(rad(a-1),rad(a+1)); H[m++]=(h & ~((1ULL<<28)-1)) | a;}
 qsort(H,m,8,cmp);
 for(u64 i=0;i+1<m;i++){u64 j=i; while(j+1<m && (H[j+1]>>28)==(H[i]>>28)) j++;
  if(j>i){for(u64 x=i;x<=j;x++)for(u64 y=x+1;y<=j;y++){u64 a=H[x]&((1ULL<<28)-1),b=H[y]&((1ULL<<28)-1);
     if(rad(a-1)==rad(b-1)&&rad(a+1)==rad(b+1)) printf("%llu %llu\n",(unsigned long long)(a<b?a:b),(unsigned long long)(a<b?b:a));}}
  i=j;}
 return 0;}
