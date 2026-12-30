"""two-corner shapes: K, a=(A-K)/t, b=(B-K)/t.  Compatibility / proper position of the pairs."""
from hooks import *
from compat import comp
import sys
def shapes2(N):
    for a in range(2,N):
        for b in range(1,a):
            for s in range(1,N):
                for r in range(1,N):
                    if a*s+b*r<=N: yield (a,)*s+(b,)*r
def go(N):
    R=collections.Counter();bad={}
    for l in sorted(shapes2(N),key=lambda l:(sum(l),l)):
        K,a,b=ab(l)
        if not a or not b: R['a or b zero']+=1;continue
        r=dict(K=K,a=a,b=b);z={k:(roots(v) if len(v)>1 else []) for k,v in r.items()}
        for x in 'Kab':
            R[x,'real-rooted',z[x] is not None]+=1
            if z[x] is None and x not in bad:bad[x]=(l,r[x])
        for x,y in ('Ka','Kb','ab'):
            ok=z[x] is not None and z[y] is not None and comp(z[x],z[y]);R[x+y,'compatible',ok]+=1
            if not ok and x+y not in bad:bad[x+y]=(l,r[x],r[y])
        # pointwise K^2-tab>=0 on t<0 is the sign statement: count shapes where a*b>=0 fails somewhere
    for k in sorted(R.items(),key=str):print(k)
    for k,v in bad.items():print('first failure',k,v)
if __name__=="__main__": go(int(sys.argv[1]))
