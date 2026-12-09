// All P-smooth numbers <= L (L<=1.8e19). Output consecutive pairs (v,v+1) and triples (v,v+1,v+2) with support bitmasks.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static int P[32],np; static u64 L; static u64*A; static size_t n,cap;
static void gen(u64 v,int i){ if(n==cap){cap*=2;A=realloc(A,cap*8);} A[n++]=v;
  for(int j=i;j<np;j++){ if(v> L/P[j]) break; gen(v*P[j],j);} }
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static unsigned mask(u64 v){unsigned m=0; for(int j=0;j<np;j++) if(v%P[j]==0){m|=1u<<j; } return m;}
int main(int c,char**argv){ int maxp=atoi(argv[1]); L=strtoull(argv[2],0,10);
  for(int p=2;p<=maxp;p++){int q=1;for(int d=2;d*d<=p;d++)if(p%d==0)q=0; if(q)P[np++]=p;}
  cap=1<<20; A=malloc(cap*8); gen(1,0); qsort(A,n,8,cmp);
  fprintf(stderr,"%d primes, %zu smooth numbers <= %llu\n",np,n,L);
  FILE*f2=fopen("pairs.txt","w"),*f3=fopen("triples.txt","w");
  for(size_t i=0;i+1<n;i++) if(A[i+1]==A[i]+1){ fprintf(f2,"%llu %u %u\n",A[i],mask(A[i]),mask(A[i]+1));
      if(i+2<n && A[i+2]==A[i]+2) fprintf(f3,"%llu %u %u %u\n",A[i],mask(A[i]),mask(A[i]+1),mask(A[i]+2)); }
  fclose(f2);fclose(f3); }
