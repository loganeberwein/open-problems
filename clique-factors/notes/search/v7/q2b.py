"""three high vertices of unlimited degree in three different accessible classes, at least one normal accessible class; a accessible classes, any m"""
from cube import *
def one(j):
    r,m,a,hp,l=j;t=time.time();c=Case(r,m,a,hp,(None,)*3);R=c.run(l,images=60);return j[:4],R[0],(R[1:4] if R[0]!='COUNTEREXAMPLE' else R[2:]),round(time.time()-t)
if __name__=="__main__":
    J=[(r,m,a,hp,float(sys.argv[1])) for r,m,a in eval(sys.argv[2]) for hp in itertools.combinations(range(1,a+1),3)]
    with Pool(1) as P:
        for x in P.imap_unordered(one,J): print(*x,flush=True)
