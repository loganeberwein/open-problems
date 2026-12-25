import itertools,sys,time,random
import numpy as np
from scipy.optimize import linprog
from nd import *
from nd2 import fskew
from lem import roots
def feasible(al,G,step=1.0,want=False,maxpts=4000):
    e=G.degree(); b=sorted(al); L=0
    while L+1 in b: L+=1
    if b and max(b)>L+1: return 'base'
    if e<=0: return ('trivial',)
    lead=G[e]; tgt=np.array([float(G[i]/lead) for i in range(e+1)])
    grid=[float(x) for x in np.arange(1,L+1+1e-9,step)]
    pts=list(itertools.combinations_with_replacement(grid,e))
    if len(pts)>maxpts: return 'big'
    S=np.array([sorted(b+list(g)) for g in pts])
    pol=np.array([np.poly([-x for x in g])[::-1] for g in pts]); sc=np.array([float(L+1)**(e-i) for i in range(e+1)]); A=pol/sc;t=tgt/sc
    if linprog(np.zeros(len(pts)),A_eq=A.T,b_eq=t,method='highs').status!=0: return None
    # order candidates: heuristic by distance of alpha polynomial
    for k in range(len(pts)):
        a=S[k]; ok=((S>=a-1e-9)&(S<=a+1+1e-9)).all(1)
        if ok.sum()<2 and not np.allclose(A[k],t): continue
        r=linprog(np.zeros(ok.sum()),A_eq=A[ok].T,b_eq=t,method='highs')
        if r.status==0:
            if want: P=[p for p,o in zip(pts,ok) if o]; return pts[k],[(p,round(float(c),4)) for p,c in zip(P,r.x) if c>1e-9]
            return (pts[k],)
    return False
def W(al):
    n=len(al); v=[]
    from fractions import Fraction as Q
    from math import comb
    f=[1]*(n+2)
    for m in range(n+2):
        x=Q(1)
        for a in al:x*=m+Q(a)
        f[m]=x
    w=[sum((-1)**j*comb(n+1,j)*f[k-j] for j in range(k+1)) for k in range(n+1)]
    from math import lcm
    D=1
    for q in w:D=lcm(D,q.denominator)
    w=[int(q*D) for q in w]
    return w
def realrooted(c):
    while c and c[-1]==0:c=c[:-1]
    return roots(c) is not None and min(c)>=0
if __name__=="__main__":
    mode=sys.argv[1]
    if mode=='lemma':
        random.seed(3);bad=0;T=time.time();n=0
        while time.time()-T<60:
            L=random.randint(2,7); e=random.randint(1,8); mult=lambda:random.choice([random.randint(1,L+1),random.randint(2,2*L+2)/2])
            g=[min(max(1,mult()),L+1) for _ in range(e)]; al=sorted(list(range(1,L+1))+g); comb_=None;cs=[]
            for _ in range(200):
                h=[min(max(1,mult()),L+1) for _ in range(e)]; be=sorted(list(range(1,L+1))+h)
                if all(x<=y<=x+1 for x,y in zip(al,be)): cs.append(be)
            if len(cs)<2: continue
            tot=[0]*(L+e+1)
            for be in cs:
                c=random.randint(1,50)*10**random.randint(0,6); tot=[a+c*b for a,b in zip(tot,W(be))]
            n+=1
            if not realrooted(tot): bad+=1; print('BAD',al,cs)
        print('box lemma random combos',n,'bad',bad)
    if mode=='skew':
        for l,mu in [((9,7),(2,0)),((8,8),(3,0)),((12,10),(4,0)),((7,6,5),(2,1,0)),((20,18),(3,0))]:
            al,G=split(fskew(l,mu)); print(l,mu,'deg',G.degree(),feasible(al,G,1.0,False,40000))
    if mode.isdigit():
        r=int(mode);M=int(sys.argv[2]);step=float(sys.argv[3]);st={};bad=[];t=time.time()
        for l in itertools.combinations_with_replacement(range(M,0,-1),r):
            c=tuple(sum(1 for x in l if x>j) for j in range(l[0]))
            if len(c)<len(l): continue
            al,G=split(fpoly(l)); q=feasible(al,G,step); k='yes' if type(q) is tuple else str(q); st[k]=st.get(k,0)+1
            if k!='yes': bad.append((l,k,G.degree()))
        print(r,'rows, parts <=',M,st,bad[:12],round(time.time()-t))
