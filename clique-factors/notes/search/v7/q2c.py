"""Q2 with unlimited degrees: three high vertices in three different accessible classes, at least one further (normal) accessible class, b>=2."""
import sys,itertools,time,subprocess,os
from near import Near
from multiprocessing import Pool
def job(t):
    r,m,a,hp,k,lim=t;T=time.time();N=Near(r,m,a,hp,(None,None,None),wt=[1,1,1]);n=N.prepare(k)
    f=f'/tmp/q2_{r}_{m}_{a}_{"".join(map(str,hp))}'
    R=N.run(lim);return t,n,R,round(time.time()-T,1)
if __name__=="__main__":
    J=[]
    for q in sys.argv[3:]:
        r,m,a=map(int,q.split(','));J+=[(r,m,a,hp,int(sys.argv[1]),float(sys.argv[2])) for hp in itertools.combinations(range(1,a+1),3)]
    with Pool(2) as P:
        for t,n,R,w in P.imap(job,J): print(t[:4],n,R if R[0]!='COUNTEREXAMPLE' else R,w,flush=True)
