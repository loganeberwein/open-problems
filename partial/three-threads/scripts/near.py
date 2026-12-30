import itertools,numpy as np,sys,collections,time
from fractions import Fraction as Q
from multiprocessing import Pool
from scipy.optimize import linprog
from pat import Gnum,poly
def fits(l):
    """returns list of (L,base extras) feasible; M=[1,l1]+[2,l2]+[3,l3]+[4,l4]; extras from all integers 1..L+1 (small shapes)"""
    H=max(l[i]+i for i in range(4));h=[float(v) for v in Gnum(l)]
    mult=lambda t:sum(i+1<=t<=l[i] for i in range(4));out=[]
    for L in range(l[0],H+1):
        forced=list(range(l[0]+1,L+1));k=6-len(forced);pts=list(range(1,L+2))
        cand=[tuple(sorted(list(q)+forced)) for q in itertools.combinations_with_replacement(pts,k)]
        E=np.array(cand);cnt=np.array([(E<=t).sum(1) for t in range(L+2)]).T   # cnt[b,t]
        mt=np.array([mult(t) for t in range(L+2)])
        P=np.array([[float(x) for x in poly([Q(v) for v in q])] for q in cand]).T/np.array(h)[:,None];P=P/P.max(0)
        for b in range(len(cand)):
            c0=cnt[b]; lo=np.r_[0,c0[:-1]]-mt
            ok=((cnt<=c0)&(cnt>=lo)).all(1)
            # quick size filter
            A=P[:,ok]
            if A.shape[1]==0:continue
            r=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=np.ones(7),method='highs')
            if r.status==0:out.append((L,cand[b]))
    return l,H,out
if __name__=="__main__":
    M=int(sys.argv[1])
    sh=[l for l in itertools.product(range(M,2,-1),repeat=4) if l[0]>=l[1]>=l[2]>=l[3] and l[0]>l[3]]
    with Pool(2) as p:
        for l,H,o in p.imap(fits,sh):
            print(l,'H',H,len(o),'by L',dict(collections.Counter(x[0] for x in o)),o[:3],flush=True)
