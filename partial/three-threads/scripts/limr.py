# limit l->infinity with fixed gaps: polynomial g_d(u) for r rows; does one interior point p suffice? exact g, LP in rational-scaled floats
import itertools,numpy as np,random,sys
from fractions import Fraction as Q
from pat import Gnum
from scipy.optimize import linprog
def g_lim(d):
    # leading form of G(l*u; l+d): evaluate G at (m=u0*l, l) for several l and extrapolate exactly by interpolation in l for each m-coefficient
    r=len(d);N=r*(r-1)//2
    # coefficient of m^k in G is polynomial in l of degree <= N-k ; get leading coefficient by finite differences
    vals=[Gnum(tuple(l+x for x in d))+[0]*(N+1) for l in range(0,N+1)]
    out=[]
    from math import comb,factorial
    for k in range(N+1):
        n=N-k;s=sum((-1)**(n-i)*comb(n,i)*vals[i][k] for i in range(n+1));out.append(Q(s,factorial(n)))
    return out
def feas(g,r,ps):
    N=len(g)-1;cols=[]
    # terms u^i (1+u)^j prod (u+p): i,j<=r, remaining factors chosen from ps
    pts=[0]+list(ps)+[1]
    for c in itertools.combinations_with_replacement(range(len(pts)),N):
        cnt=[c.count(t) for t in range(len(pts))]
        # at most r extras may cross each point: box condition in the limit, base = given multiplicities
        yield cnt
def test(d,ps,base):
    r=len(d);N=r*(r-1)//2;g=g_lim(d);pts=[Q(0)]+list(ps)+[Q(1)]
    # base counts: cumulative number of zeros <= pts[t]; allowed cumulative in [base-r, base]
    B=np.cumsum(base);cols=[]
    def rec(t,left,cum,cnt):
        if t==len(pts)-1:
            cols.append(cnt+[left]);return
        for a in range(left+1):
            if B[t]-r<=cum+a<=B[t]:rec(t+1,left-a,cum+a,cnt+[a])
    rec(0,N,0,[])
    A=[]
    for cnt in cols:
        p=[Q(1)]
        for x,k in zip(pts,cnt):
            for _ in range(k):p=[(p[i-1] if i else 0)+(x*p[i] if i<len(p) else 0) for i in range(len(p)+1)]
        A.append([float(a/b) for a,b in zip(p,g)])
    A=np.array(A).T;A/=A.max(0);res=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=np.ones(N+1),method='highs');return res.status==0
random.seed(1)
for r,mids in ((4,1),(5,1),(6,1),(6,2)):
    N=r*(r-1)//2;ok=0;tot=0;bad=[]
    for _ in range(24):
        gaps=[random.choice([1,1,2,3,5,12]) for _ in range(r-1)];d=tuple(sum(gaps[i:]) for i in range(r-1))+(0,);avg=Q(sum(gaps),r-1);tot+=1;f=False
        for c in (Q(1),Q(3,2),Q(2,3),Q(2),Q(1,2)):
            if mids==1:
                ps=[1/(1+c*avg)];bs=[[r-j,N-r+j,0] for j in range(0,2)]
            else:
                ps=sorted([1/(1+c*avg*Q(3,2)),1/(1+c*avg/Q(3,2))]);bs=[[r,(N-r)-(N-r)//2,(N-r)//2,0],[r,(N-r)//2,(N-r)-(N-r)//2,0]]
            if any(test(d,ps,b) for b in bs):f=True;break
        ok+=f
        if not f:bad.append(gaps)
    print('rows',r,'interior points',mids,'feasible',ok,'of',tot,bad[:4],flush=True)
