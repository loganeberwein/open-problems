from near import *
from multiprocessing import Pool
def job(j):
    r,m,a,hp,bd,k,lim=j;c=Near(r,m,a,hp,bd)
    if not c.ok: return j,('IMPOSSIBLE',),0
    t=time.time();c.prepare(k);R=c.run(lim);return j,R,round(time.time()-t,1)
def go(r,m,bd,same,k=3,lim=60,procs=2,verbose=True,filt=None):
    J=[(r,m,a,hp,bd,k,lim) for a,hp in placements(m,len(bd),same) if filt is None or filt(a,hp)];res={};bad=[];T=time.time();tm=[]
    with Pool(procs) as P:
        for j,R,t in P.imap_unordered(job,J):
            res[R[0]]=res.get(R[0],0)+1;tm.append((t,j[2:4]))
            if t>20: print('   ',j[2:4],R,t,len(tm),round(time.time()-T),flush=True)
            if R[0] in ('TIMEOUT','COUNTEREXAMPLE'): bad.append((j[2:4],R[0]))
    if verbose: print((r,m),'bounds',bd,'placements',len(J),res,'wall',round(time.time()-T),'slowest',sorted(tm,reverse=True)[:4],'open',bad[:60],flush=True)
    return res,bad
if __name__=="__main__":
    if sys.argv[1]=='control':
        for r,m in ((3,4),(3,5),(4,5)): go(r,m,(None,None),(0,1))
        go(3,5,(6,5),()); go(3,5,(7,6),()); go(3,4,(4,3,3),(1,2)); go(3,4,(5,4,4),(1,2)); go(4,4,(4,3,3),(1,2)); go(3,5,(6,5,4,4),(2,3))
    else:
        go(int(sys.argv[1]),5,(6,5,4,4),(2,3),k=int(sys.argv[2]),lim=float(sys.argv[3]))
