"""one case -> CNF -> CaDiCaL LRAT -> independent check.  Spec: ('P',r,a,hp,k) = placement; ('B',r,tt,E,leaf,s,k,chain) = H[B] fixed (two accessible classes)"""
import sys,os,subprocess,time,hashlib,json,shutil
from near import Near
from fixb import build
CAD=os.environ.get('CADICAL') or shutil.which('cadical') or 'cadical';HERE=os.path.dirname(os.path.abspath(__file__));BD=(6,5,4,4)
def make(sp):
    if sp[0]=='P': N=Near(sp[1],5,sp[2],sp[3],BD);ok=N.ok; ok and N.prepare(sp[4]);return N if ok else None
    return build(*sp[1:])
def name(sp): return '_'.join(''.join(c for c in str(x).replace(', ','').replace(',','') if c.isalnum()) or 'none' for x in sp)
def run(sp,out='/tmp/c7',keep=None):
    t=time.time();os.makedirs(out,exist_ok=True);N=make(sp);nm=name(sp);f=os.path.join(out,nm)
    if N is None: return nm,'IMPOSSIBLE'
    lazy=[]
    if sp[0]=='P' and sp[1]<=4:
        R=N.run(3000.)
        assert R[0]=='UNSAT',(sp,R[:2]);lazy=[N.clauseF(x[1],x[2]) if x[0]=='F' else N.clauseS(x[1],x[2]) for x in N.lazy]
    cl=N.cl+lazy
    with open(f+'.cnf','w') as g:
        g.write(f"p cnf {N.nv} {len(cl)}\n");g.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
    r=subprocess.run([CAD,'-q','--unsat','--lrat','--no-binary',f+'.cnf',f+'.lrat'],capture_output=True)
    if r.returncode!=20: return nm,'SAT?' if r.returncode==10 else r.returncode
    c=subprocess.run([os.path.join(HERE,'lratchk2'),f+'.cnf',f+'.lrat'],capture_output=True,text=True).stdout.split()
    h=hashlib.sha256(open(f+'.cnf','rb').read()).hexdigest();sz=os.path.getsize(f+'.lrat')
    if keep: keep(f,N,cl,len(lazy))
    os.remove(f+'.lrat');os.remove(f+'.cnf')
    return nm,c[0],dict(clauses=len(cl),lazy=len(lazy),steps=int(c[1]) if len(c)>1 else 0,lrat_bytes=sz,cnf_sha256=h,sec=round(time.time()-t,1))
if __name__=="__main__":
    print(run(('P',4,2,(1,2,1,2),4)));print(run(('P',4,1,(1,1,1,1),4)));print(run(('B',5,'WWBB',((4,5),),(0,0),3,4,True)));print(run(('P',5,3,(1,2,0,0),4)))
