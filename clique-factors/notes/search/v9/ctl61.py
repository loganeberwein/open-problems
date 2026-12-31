"""control: m=6, a=1, r=2,..,8.  facts=1 uses 0.2/2.2/2.4 as clauses, facts=0 nothing but the encoding"""
import sys,time,json,itertools
from multiprocessing import Pool
from near import Near
from best import placements
import facts
BD=(8,7,6,5,5)
def job(t):
    r,hp,k,f,lim=t;Near.CARD=True;N=Near(r,6,1,hp,BD,order=True);
    if not N.ok: return t,'nofit',0,0
    T=time.time();N.prepare(k)
    if f: N.cl+=facts.facts1(N)
    if N.n+3<=31: q=N.run(lim);res=q[0];n=q[1]
    else:
        from pysat.solvers import Cadical153
        import cert,ext,subprocess,os
        fn=f'/tmp/c61_{os.getpid()}';ext.cnf(N,N.cl,fn+'.cnf');rc=subprocess.run([cert.CAD,'-q','-t',str(int(lim)),fn+'.cnf'],capture_output=True).returncode;res={20:'UNSAT',10:'SAT(static)'}.get(rc,'TIMEOUT');n=0
    return t,res,n,round(time.time()-T,1)
if __name__=="__main__":
    f=int(sys.argv[1]);k=int(sys.argv[2]);lim=float(sys.argv[3]);P=[hp for a,hp in placements(6,5,(3,4)) if a==1]
    print(len(P),'placements',flush=True)
    from collections import Counter
    for r in map(int,sys.argv[4].split(',')):
        c=Counter();T=time.time();o=[]
        with Pool(2) as p:
            for t,res,n,w in p.imap_unordered(job,[(r,hp,k,f,lim) for hp in P]):
                c[res]+=1
                if res not in('UNSAT','nofit'): o.append((t[1],res,n))
        print('r',r,'facts',f,'k',k,dict(c),round(time.time()-T),o[:12],flush=True)
