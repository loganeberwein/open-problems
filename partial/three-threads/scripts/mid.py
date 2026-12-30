import itertools,numpy as np,sys,random
from fractions import Fraction as Q
from multiprocessing import Pool
from scipy.optimize import linprog
from pat import Gnum,poly
from sbase import missed
def boxok(l,e0,e):
    # full multisets, sorted compare, exact rationals, but only counting: do directly for small; for large use thresholds
    pts=sorted(set([x for x in e0]+[x+1 for x in e0]+list(e)+[l[i]+d for i in range(4) for d in(0,1,2)]+[1,2,3,4,5]))
    N=lambda E,t:sum(x<=t for x in E)+sum(max(0,min(l[i],int(t//1))-i) for i in range(4))
    # e0<=e : N_e<=N_e0 at all t ; e<=e0+1 : N_e(t)>=N_e0(t-1)
    T=set();
    for x in pts:T|={x,x-Q(1,1000)}
    for x in list(T):T|={Q(int(x//1))}
    return all(N(e,t)<=N(e0,t) and N(e,t)>=N(e0,t-1) for t in T if t>=0)
def test(l,p,e0=None,ret=False):
    L4,L3,L2,L1=[v+1 for v in l[::-1]];p=Q(p);e0=e0 or (1,1,2,3,p,p)
    pts=sorted(set([1,2,3,4,p,p+1,L4,L3,L2,L1]));pts=[Q(x) for x in pts if 1<=x<=L1]
    cand=[q for q in itertools.combinations_with_replacement(pts,6) if boxok(l,e0,q)]
    if not cand:return False
    h=[Q(v) for v in Gnum(l)];A=np.array([[float(x/y) for x,y in zip(poly(list(q)),h)] for q in cand]).T;A/=A.max(0)
    r=linprog(np.zeros(len(cand)),A_eq=A,b_eq=np.ones(7),method='highs')
    if ret:return [(tuple(map(str,cand[i])),v) for i,v in enumerate(r.x) if v>1e-12] if r.status==0 else None
    return r.status==0
def job(l):
    D=l[0]-l[3];out=[]
    for c in (Q(1,4),Q(1,3),Q(1,2)):
        for a in (0,1,2):
            p=a+Q(l[3])/(1+c*D)
            if p>=1 and test(l,p):out.append((str(c),a))
    return l,out
if __name__=="__main__":
    random.seed(2)
    if sys.argv[1]=='big':
        sh=[(103,102,101,100),(105,103,102,100),(1003,1002,1001,1000),(1010,1006,1003,1000),(1030,1020,1010,1000),(1000,900,850,700),(100,90,80,70),(1000,999,950,700),(100,99,99,98),(100,100,99,98),(100,99,98,98),(200,200,150,120),(1000,1000,999,998)]
    else:
        M=int(sys.argv[1]);sh=[l for l in itertools.product(range(M,2,-1),repeat=4) if l[0]>=l[1]>=l[2]>=l[3] and l[0]>l[3] and missed(l)]
    ok={};bad=[]
    with Pool(2) as P:
        for l,o in P.imap(job,sh):
            for x in o:ok[x]=ok.get(x,0)+1
            if not o:bad.append(l)
            if sys.argv[1]=='big':print(l,o,flush=True)
    print(len(sh),ok,'bad',len(bad),bad[:80])
