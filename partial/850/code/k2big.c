// All x<=X, y<=Y (y!=x) with rad(y)=rad(x), rad(y+1)=rad(x+1). Enumerate smooth numbers on the side with fewer primes.
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static unsigned X; static u64 Y; static unsigned *spf; static int NT;
static int primesof(u64 n,u64*ps){int k=0; while(n>1){u64 p=spf[n]; ps[k++]=p; while(n%p==0) n/=p;} return k;}
static int hasrad(u64 n,u64*ps,int k){ for(int i=0;i<k;i++){ if(n%ps[i]) return 0; while(n%ps[i]==0) n/=ps[i]; } return n==1; }
static u64 rad3(u64 v){ // rad of v via trial division (v up to 1e18): only used for K3 check on hits
  u64 r=1; for(u64 p=2;p*p<=v;p+=(p==2?1:2)) if(v%p==0){r*=p; while(v%p==0) v/=p;} return v>1?r*v:r; }
typedef struct{u64 x; u64*ps; int k; u64*qs; int kq; int side; FILE*f;} ctx;
static void dfs(ctx*c,u64 v,int i){
  // v currently has all primes ps[0..k-1] at least once; extend by multiplying primes from index i
  // test v
  u64 y = c->side==0? v : v-1;   // side0: v=y ; side1: v=y+1
  if(y!=c->x && y>0){
    u64 other = c->side==0? y+1 : y;
    if(hasrad(other,c->qs,c->kq)){
      u64 x=c->x; u64 r2x=rad3(x+2), r2y=rad3(y+2);
      fprintf(c->f,"%llu %llu %s\n",x,y, r2x==r2y?"K3!!!":"k2");
    }
  }
  for(int j=i;j<c->k;j++){ u64 p=c->ps[j]; if(v> Y/p) continue; dfs(c,v*p,j); }
}
typedef struct{unsigned lo,hi; int id;} job;
static void*work(void*a){ job*J=a; char fn[32]; sprintf(fn,"big_%d.txt",J->id); FILE*f=fopen(fn,"w");
  u64 pa[20],pb[20];
  for(unsigned x=J->lo;x<=J->hi;x++){
    int ka=primesof(x,pa), kb=primesof(x+1,pb);
    ctx c; c.x=x; c.f=f;
    if(ka<=kb){c.ps=pa;c.k=ka;c.qs=pb;c.kq=kb;c.side=0;} else {c.ps=pb;c.k=kb;c.qs=pa;c.kq=ka;c.side=1;}
    u64 r=1; for(int i=0;i<c.k;i++) r*=c.ps[i];
    if(r<=Y) dfs(&c,r,0);
  }
  fclose(f); return 0; }
int main(int argc,char**argv){ X=atoi(argv[1]); Y=strtoull(argv[2],0,10); NT=atoi(argv[3]);
  spf=calloc(X+3,sizeof(unsigned)); for(unsigned i=2;i<X+3;i++) if(!spf[i]) for(u64 j=i;j<X+3;j+=i) if(!spf[j]) spf[j]=i;
  pthread_t t[8]; job J[8]; unsigned ch=X/NT+1;
  for(int k=0;k<NT;k++){J[k].lo=1+k*ch; J[k].hi=(k==NT-1)?X:(k+1)*ch; J[k].id=k; pthread_create(&t[k],0,work,&J[k]);}
  for(int k=0;k<NT;k++) pthread_join(t[k],0); }
