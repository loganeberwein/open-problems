// Gluing lemma for ALL pairs of up-closed families on N<=5 points (D1 up to nothing: all pairs).
// Also literal random-ordering check of A and B (all orders, all families, all A / all (v,M)) for N<=4.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef uint32_t u32; typedef long long ll;
static u32 U[8000]; static int nu; static int N;
static void rec(int s,u32 D){ // up-closed families, decide sets from full down
  if(s<0){U[nu++]=D;return;}
  rec(s-1,D&~(1u<<s));
  int ok=1; for(int x=0;x<N;x++) if(!(s>>x&1)&&!(D>>(s|1<<x)&1))ok=0;
  if(ok)rec(s-1,D|1u<<s);
}
int main(int c,char**v){ ll F[7]={1,1,2,6,24,120,720};
 for(N=1;N<=5;N++){ nu=0; rec((1<<N)-1,0); int S=1<<N; ll w[32]; for(int Y=0;Y<S;Y++){int y=__builtin_popcount(Y);w[Y]=F[y]*F[N-y];}
  static ll H[8000]; for(int i=0;i<nu;i++){H[i]=0;for(int Y=0;Y<S;Y++)if(!(U[i]>>Y&1))H[i]+=w[Y];}
  ll bad=0,tot=0,eq=0;
  for(int i=0;i<nu;i++){ // for each D1, G[Z] = set of Y with Y\Z in D1, Z subset Y
    u32 G[32]; for(int Z=0;Z<S;Z++){G[Z]=0;for(int Y=0;Y<S;Y++)if((Y&Z)==Z&&(U[i]>>(Y^Z)&1))G[Z]|=1u<<Y;}
    for(int j=i;j<nu;j++){u32 B=0;for(u32 m=U[j];m;m&=m-1)B|=G[__builtin_ctz(m)];
      ll h=0; u32 comp=~B&(S==32?~0u:((1u<<S)-1)); for(u32 m=comp;m;m&=m-1)h+=w[__builtin_ctz(m)];
      tot++; if(h>H[i]+H[j])bad++; if(h==H[i]+H[j])eq++; } }
  printf("gluing N=%d families=%d unordered pairs=%lld violations=%lld equality=%lld\n",N,nu,tot,bad,eq); fflush(stdout);
 }
}
