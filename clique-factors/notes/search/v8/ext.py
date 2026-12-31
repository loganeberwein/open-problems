"""solve a case, trim, and check original and trimmed proof with lrat-check (drat-trim) and cake_lpr"""
import cert,certall,subprocess,os,sys,time,json
X=os.path.join(os.environ.get('LRAT_TOOLS','.'),'');H=os.path.dirname(os.path.abspath(__file__))
def sh(*a):
    t=time.time();r=subprocess.run(list(a),capture_output=True,text=True,errors='replace');return (r.stdout+r.stderr),round(time.time()-t,1)
def cnf(N,cl,f):
    with open(f,'w') as g: g.write(f"p cnf {N.nv} {len(cl)}\n");g.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
def build(sp):
    N=cert.make(sp)
    if N is None: return None,None
    lazy=[]
    if sp[0]=='P' and sp[1]<=4:
        assert N.run(3000.)[0]=='UNSAT';lazy=[N.clauseF(x[1],x[2]) if x[0]=='F' else N.clauseS(x[1],x[2]) for x in N.lazy]
    return N,N.cl+lazy
def full(sp,ck=('lrat','cake'),orig=True,out='/tmp/c8'):
    os.makedirs(out,exist_ok=True);N,cl=build(sp)
    if N is None: return None
    f=f'{out}/{cert.name(sp)}';cnf(N,cl,f+'.cnf');t=time.time();r=subprocess.run([cert.CAD,'-q','--unsat','--lrat','--no-binary',f+'.cnf',f+'.lrat'],capture_output=True).returncode;ts=round(time.time()-t,1)
    assert r==20,(sp,r);o,tt=sh(H+'/lrattrim',f+'.cnf',f+'.lrat',f+'.c.cnf',f+'.c.lrat');v=list(map(int,o.split()));res=dict(case=cert.name(sp),cadical=ts,raw_steps=v[0],raw_hints=v[1],core=v[2],steps=v[3],hints=v[4],lits=v[5])
    for tag in (('','orig'),('.c','trim')) if orig else (('.c','trim'),):
        if 'lrat' in ck: o,t=sh(X+'drat-trim/lrat-check',f+tag[0]+'.cnf',f+tag[0]+'.lrat');res['lrat-check '+tag[1]]=('VERIFIED' if 'c VERIFIED' in o else o[-200:],t)
        if 'cake' in ck: o,t=sh(X+'cake_lpr/cake_lpr',f+tag[0]+'.cnf',f+tag[0]+'.lrat');res['cake_lpr '+tag[1]]=(o.strip()[-120:],t)
    for e in ('.cnf','.lrat','.c.cnf','.c.lrat'): os.remove(f+e)
    return res
if __name__=="__main__":
    for sp in (('P',4,2,(1,2,1,2),4),('P',4,1,(1,1,1,1),4),('P',5,3,(1,2,0,0),4)): print(full(sp),flush=True)
    print(full(certall.specs('a2struct')[5]))
