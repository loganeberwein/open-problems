"""control m=6, a=1 with hard time limits: static clauses with k moves (k=3,4), facts 0.2/2.2/2.4 as clauses, CaDiCaL; if satisfiable and few vertices, lazy search in a killable process"""
import sys,time,os,subprocess,multiprocessing as mp
from collections import Counter
from near import Near
from best import placements
import facts,cert,ext
BD=(8,7,6,5,5)
def lazy(r,hp,k,q):
    Near.CARD=True;N=Near(r,6,1,hp,BD,order=True);N.prepare(k);N.cl+=facts.facts1(N);q.put(N.run(10**6)[:2])
def job(t):
    r,hp,ks,lim=t;T=time.time();fn=f'/tmp/c61_{os.getpid()}'
    for k in ks:
        Near.CARD=True;N=Near(r,6,1,hp,BD,order='S9')
        if not N.ok: return t,'nofit',0
        N.prepare(k);N.cl+=facts.facts1(N);ext.cnf(N,N.cl,fn+'.cnf');rc=subprocess.run([cert.CAD,'-q','-t',str(lim),fn+'.cnf'],capture_output=True).returncode;os.remove(fn+'.cnf')
        if rc==20: return t,f'UNSAT',round(time.time()-T,1)
        if rc!=10: break
    if rc==10 and N.n+3<=31:
        q=mp.Queue();p=mp.Process(target=lazy,args=(r,hp,ks[0],q));p.start()
        try: res=q.get(timeout=lim*3)[0]
        except Exception: res='TIMEOUT'
        p.kill();p.join();return t,res,round(time.time()-T,1)
    return t,'SAT(static clauses only)' if rc==10 else 'TIMEOUT',round(time.time()-T,1)
if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor,as_completed
    P=[hp for a,hp in placements(6,5,(3,4)) if a==1];lim=int(sys.argv[1])
    for r in map(int,sys.argv[2].split(',')):
        ks=(3,) if r<=6 else (2,);c=Counter();T=time.time();o=[]
        with ProcessPoolExecutor(2) as ex:
            for f in as_completed([ex.submit(job,(r,hp,ks,lim)) for hp in P]):
                t,res,w=f.result();c[res]+=1
                if sum(c.values())%100==0: print('  r',r,dict(c),round(time.time()-T),flush=True)
                if res not in('UNSAT','nofit'): o.append(t[1])
        print('r',r,dict(c),round(time.time()-T),'open',len(o),sorted(o)[:30],flush=True)
