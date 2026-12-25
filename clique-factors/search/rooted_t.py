# rooted statement with only h highs (t = h+1 deficient vertices)
import sys
from rooted import *
def job2(a):
    r,m,pat,lim=a;R=cegar(r,m,pat,None,lim);return pat,(R if R is None or R[0]!='UNSAT' else R[:4])
if __name__=="__main__":
    from multiprocessing import Pool
    r,m,h,lim=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
    c={}
    with Pool(2) as p:
        for pat,R in p.imap_unordered(job2,[(r,m,q,lim) for q in pats(m-1,h)]):
            k=R[0] if R else 'IMPOSSIBLE';c[k]=c.get(k,0)+1
            print(pat,R if k!='COUNTEREXAMPLE' else R,flush=True)
    print('r',r,'m',m,'h',h,c)
