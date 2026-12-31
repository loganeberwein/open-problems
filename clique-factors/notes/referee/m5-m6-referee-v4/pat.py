"""(3) all patterns of 1.8: recount with cntm, and compare with my own program (ip.py model), projected to the number of y of each partner type."""
import sys,itertools as it,time
sys.path.insert(0,'/home/claude/m6')
import cntm,ip
from collections import Counter
from multiprocessing import Pool
def canon(loc,m):       # loc: tuple of classes with X0 = m-2 ; classes 0..m-3 interchangeable
    return loc
def a(j):
    m,l,r=j; D=cntm.bounds(m); S=cntm.solve(m,D,l,enum=r); return (tuple(l.values()),r,len(S),sum(all(not all(t) or True for t in s) for s in S),S)
if __name__=='__main__':
    for m,R in ((5,range(2,9)),(6,range(2,11))):
        D=cntm.bounds(m);P=list(cntm.places(m,D));t=time.time()
        with Pool(2) as p: O=p.map(a,[(m,l,r) for l in P for r in R],chunksize=4)
        c=Counter();b=Counter()
        for l,r,n,_,S in O: c[r]+=n;b[sum(q==m-2 for q in l)]+=n
        print('m',m,'placements',len(P),'patterns by r',dict(sorted(c.items())),'total',sum(c.values()),'by beta',dict(sorted(b.items())),round(time.time()-t),flush=True)
        import pickle;pickle.dump([(l,r,S) for l,r,n,_,S in O],open(f'pat{m}.pkl','wb'))
