import sys,time,subprocess,os,cert,ext
from near import Near
BD=(6,5,4,4)
def go(r,a,hp,k,order,m=5,bd=BD,extra=None,lim=300,keepcl=False):
    N=Near(r,m,a,hp,bd,order=order)
    if not N.ok: return None
    N.prepare(k)
    if extra: extra(N)
    cl=N.cl;f=f'/tmp/c8/x{os.getpid()}';os.makedirs('/tmp/c8',exist_ok=True);ext.cnf(N,cl,f+'.cnf');t=time.time()
    try: rc=subprocess.run([cert.CAD,'-q','--unsat','--lrat','--no-binary','-t',str(lim),f+'.cnf',f+'.lrat'],capture_output=True).returncode
    except Exception as e: return e
    t=round(time.time()-t,1)
    if rc!=20: return dict(rc=rc,t=t,cl=len(cl))
    v=list(map(int,ext.sh('./lrattrim',f+'.cnf',f+'.lrat')[0].split()));return dict(t=t,cl=len(cl),core=v[2],steps=v[3],hints=v[4])
if __name__=="__main__":
    for sp in ((4,1,(1,1,1,1)),(4,2,(1,2,1,2)),(4,3,(1,2,3,0)),(5,3,(1,2,0,0)),(5,3,(0,0,0,0))):
        for o in (True,'S1','S2','S9'): print(sp,o,go(*sp[:3],4 if sp[0]<6 else 3,o),flush=True)
