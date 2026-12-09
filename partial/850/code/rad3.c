// For n in [2,N]: compute R(n)=rad(n(n+1)(n+2)) via segmented sieve; report min R/n and all n with R(n) < n^{alpha}.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
typedef unsigned long long u64;
static u64 N; static int *primes; static int np; static int NT;
typedef struct {u64 lo,hi; double best; u64 bestn; int id;} job;
static void *work(void *a){
  job *J=(job*)a; const u64 SEG=1<<22;
  u64 *rem=malloc((SEG+2)*8), *rad=malloc((SEG+2)*8);
  J->best=1e300; J->bestn=0;
  char fn[64]; sprintf(fn,"hits_%d.txt",J->id); FILE*f=fopen(fn,"w");
  for(u64 s=J->lo; s<=J->hi; s+=SEG){
    u64 e=s+SEG+2; // need values s..e-1 (covers n,n+1,n+2)
    u64 L=e-s;
    for(u64 i=0;i<L;i++){rem[i]=s+i; rad[i]=1;}
    for(int k=0;k<np;k++){ u64 p=primes[k]; if(p*p>e) break;
      u64 st=((s+p-1)/p)*p;
      for(u64 v=st; v<e; v+=p){ u64 i=v-s; rad[i]*=p; while(rem[i]%p==0) rem[i]/=p; }
    }
    for(u64 i=0;i<L;i++) if(rem[i]>1) rad[i]*=rem[i];
    u64 top = (s+SEG-1<J->hi)? s+SEG-1 : J->hi;
    for(u64 n=s;n<=top;n++){ u64 i=n-s;
      // rad of product = rad(n)*rad(n+1)*rad(n+2)/ (2 if n even, since n and n+2 share 2)
      long double R=(long double)rad[i]*rad[i+1]*rad[i+2]; if(n%2==0) R/=2;
      double r=(double)(R/(long double)n);
      if(r<J->best){J->best=r;J->bestn=n;}
      if(n>=100 && R < powl((long double)n,1.60L)) fprintf(f,"%llu %.6Lf\n",n, logl(R)/logl((long double)n));
    }
  }
  fclose(f); return 0;
}
int main(int c,char**v){ N=strtoull(v[1],0,10); NT=atoi(v[2]);
  u64 S=(u64)sqrtl((long double)N+3)+2; char*cmp=calloc(S+1,1); primes=malloc(sizeof(int)*S); np=0;
  for(u64 i=2;i<=S;i++){ if(!cmp[i]){primes[np++]=i; for(u64 j=i*i;j<=S;j+=i)cmp[j]=1;} }
  pthread_t t[64]; job J[64]; u64 chunk=N/NT+1;
  for(int k=0;k<NT;k++){J[k].lo=2+k*chunk; J[k].hi=(k==NT-1)?N:1+(k+1)*chunk; J[k].id=k; pthread_create(&t[k],0,work,&J[k]);}
  double best=1e300; u64 bn=0;
  for(int k=0;k<NT;k++){pthread_join(t[k],0); if(J[k].best<best){best=J[k].best;bn=J[k].bestn;}}
  printf("N=%llu  min rad(n(n+1)(n+2))/n = %.6f at n=%llu\n",N,best,bn);
}
