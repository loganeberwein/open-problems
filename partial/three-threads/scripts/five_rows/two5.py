# five rows, limit: two interior points p1<p2 (base: 5 lows, a copies of p1, 5-a of p2). strict margin t = max min-coefficient (columns normalised), so tolerance cannot fake feasibility
import itertools,random,numpy as np,sys
from fractions import Fraction as Q
from scipy.optimize import linprog
from lim5 import g_lim
def cands(a):
    out=[]
    for i in range(6):
        for x in range(11-i):
            for y in range(11-i-x):
                h=10-i-x-y
                if h<=5 and a<=i+x<=5+a:out.append((i,x,y,h))
    return out
def poly(t,p1,p2):
    f=np.array([1.]);
    for r,k in zip((0.,p1,p2,1.),t):
        for _ in range(k):f=np.convolve(f,[r,1.])
    return f   # low->high? conv of [r,1]: coefficient order low->high
def margin(g,p1,p2,a):
    T=cands(a);A=np.array([poly(t,p1,p2) for t in T]).T/g[:,None];s=A.max(0);A=A/s
    n=len(T);r=linprog(np.r_[np.zeros(n),-1],A_eq=np.c_[A,A.sum(1)],b_eq=np.ones(11),bounds=[(0,None)]*(n+1),method='highs')
    return -r.fun if r.status==0 else -1
if __name__=="__main__":
    V=[1,2,5,20]
    pats=list(itertools.product(V,repeat=4));random.seed(2);random.shuffle(pats);pats=[(1,1,1,1),(1,3,1,12),(2,3,2,12),(4,30,4,30),(2,30,1,2)]+pats[:60]
    for sp in (1.3,1.6,2,3,5):
        for a in (2,3):
            res=[]
            for g in pats:
                d=tuple(sum(g[i:]) for i in range(4))+(0,);G=np.array([float(v) for v in g_lim(d)]);q0=4/sum(g);best=(-1,0)
                for c in (.5,.7,.85,1,1.2,1.5,2):
                    q1,q2=q0*c/sp**.5,q0*c*sp**.5;m=margin(G,q1/(1+q1),q2/(1+q2),a)
                    if m>best[0]:best=(m,c)
                res.append(best)
            print('ratio',sp,'a',a,'feasible with margin>1e-6:',sum(r[0]>1e-6 for r in res),'of',len(pats),'worst',[(pats[i],'%.1e'%res[i][0]) for i in np.argsort([r[0] for r in res])[:4]],flush=True)
