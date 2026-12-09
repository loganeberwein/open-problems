// Fake world: only the TOTAL radical rad(n(n+1)(n+2)) is required to match (prime-to-shift assignment forgotten).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
typedef struct{u64 r; unsigned n;} rec;
int cmp(const void*a,const void*b){const rec*x=a,*y=b; return x->r<y->r?-1:x->r>y->r?1:(x->n<y->n?-1:1);}
int main(int c,char**v){unsigned N=atoi(v[1]); u64*rad=malloc((N+3)*8); char*cm=calloc(N+3,1);
 for(unsigned i=0;i<N+3;i++)rad[i]=1;
 for(unsigned p=2;p<N+3;p++) if(!cm[p]) for(u64 j=p;j<N+3;j+=p){rad[j]*=p; if(j>p)cm[j]=1;}
 rec*R=malloc(sizeof(rec)*N); for(unsigned n=1;n<=N;n++){u64 r=rad[n]*rad[n+1]; r=(r/ (n%2==0?2:1))*rad[n+2]; if(n%2==0){} R[n-1]=(rec){0,n};
   // exact rad of product: rad(n)rad(n+1)rad(n+2)/2 if n even (2 shared by n,n+2)
   unsigned __int128 t=(unsigned __int128)rad[n]*rad[n+1]*rad[n+2]; if(n%2==0) t/=2; R[n-1].r=(u64)t; }
 qsort(R,N,sizeof(rec),cmp); int cnt=0;
 for(unsigned i=0;i+1<N;i++) if(R[i].r==R[i+1].r){ if(cnt<15) printf("n=%u m=%u  rad=%llu\n",R[i].n,R[i+1].n,R[i].r); cnt++; }
 printf("collisions of total radical up to %u: %d\n",N,cnt);}
