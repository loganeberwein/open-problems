// equitable colouring of the vertex set X (bitmask) with classes of size r; returns 1 and the classes, or 0
#include <cstdint>
#include <cstdlib>
typedef uint32_t u; static u A[32]; static int R; static unsigned rs;
static inline int pc(u x){return __builtin_popcount(x);} static unsigned rnd(){rs=rs*1103515245u+12345u;return rs>>16;}
static int rec(u X,u*out);
static int ext(u X,u C,u L,int s,u*out){ if(s==R){ if(rec(X&~C,out+1)){out[0]=C;return 1;} return 0;}
  while(pc(L)>=R-s){ int b=-1,bd=-1; for(u t=L;t;t&=t-1){int a=__builtin_ctz(t),d=pc(A[a]&X)*8+(rnd()&7);if(d>bd)bd=d,b=a;}
    L&=~(1u<<b); if(ext(X,C|1u<<b,L&~A[b],s+1,out)) return 1;} return 0;}
static int rec(u X,u*out){ if(!X) return 1; int v=-1,bd=-1; for(u t=X;t;t&=t-1){int a=__builtin_ctz(t),d=pc(A[a]&X)*8+(rnd()&7);if(d>bd)bd=d,v=a;}
  return ext(X,1u<<v,X&~A[v]&~(1u<<v),1,out);}
extern "C" int equi(const u*adj,int n,int r,u X,unsigned seed,u*out){for(int i=0;i<n;i++)A[i]=adj[i];R=r;rs=seed;return rec(X,out);}
