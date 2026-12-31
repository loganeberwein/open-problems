from near import *
from multiprocessing import Pool
def job(t):
    r,hp,k,lim=t;c=Near(r,5,3,hp,(6,5,4,4));T=time.time();n=c.prepare(k);return t,n,c.run(lim)[:5],round(time.time()-T,1)
if __name__=="__main__":
    J=[(6,(i,j,0,0),3,900.) for i in (1,2,3) for j in (1,2,3)]+[(6,(i,0,0,0),3,900.) for i in (1,2,3)]+[(7,(i,j,0,0),3,900.) for i in (1,2,3) for j in (1,2,3)]
    with Pool(2) as P:
        for x in P.imap_unordered(job,J): print(*x[:2],x[2][:1] if x[2][0]!='COUNTEREXAMPLE' else x[2],x[2][1:3],x[3],flush=True)
