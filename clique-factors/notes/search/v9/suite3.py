"""final reduced suite for m=5.  Families: a2 (sections 3: r>=5), r34a2 (section 3 at r=3,4), r4a1 (section 1 at r=4), r3a1, r2.  a=3 for all r: runb1.py 5."""
import sys,json,os,subprocess,time,hashlib,pickle
from multiprocessing import Pool
import cert,ext,facts,fixb,suite2
from near import Near
from best import placements
X=ext.X;BD=(6,5,4,4)
def specs(fam):
    P=list(placements(5,4,(2,3)))
    if fam=='a2': return suite2.specs('a2')
    if fam=='r34a2': return pickle.load(open('r34a2.pkl','rb'))
    if fam=='r4a1': return suite2.specs('r4a1')
    if fam=='r3a1': return [('P',3,a,hp) for a,hp in P if a==1]
    if fam=='r2': return [('P',2,a,hp) for a,hp in P if a<3]
def one(sp):
    nm=cert.name(sp);T=time.time();best=None;f=f'/tmp/c12/{nm}';os.makedirs('/tmp/c12',exist_ok=True)
    for card,k in ((True,4),(False,4)):
        Near.CARD=card
        if sp[0]=='B': N=fixb.build(*sp[1:6],k,sp[6],True,order='B')
        else:
            N=Near(sp[1],5,sp[2],sp[3],BD,order='S9' if sp[2]==1 else True)
            if not N.ok: return dict(case=nm,impossible=True)
            N.prepare(k)
            if sp[2]==1 and sp[1]>=3: N.cl+=facts.facts1(N)
        cl=N.cl;lz=0
        if sp[1]<=4:
            R=N.run(900.)
            if R[0]!='UNSAT': return dict(case=nm,FAILED=True,why=str(R[:2]))
            L=[N.clauseF(x[1],x[2]) if x[0]=='F' else N.clauseS(x[1],x[2]) for x in N.lazy];lz=len(L);cl=cl+L
        ext.cnf(N,cl,f+'.cnf');r=subprocess.run([cert.CAD,'-q','--unsat','--lrat','--no-binary','-t','900',f+'.cnf',f+'.lrat'],capture_output=True).returncode
        if r==20:
            v=list(map(int,ext.sh('./lrattrim',f+'.cnf',f+'.lrat',f+'.c.cnf',f+'.c.lrat')[0].split()))
            if best is None or v[4]<best['hints']:
                ok1='c VERIFIED' in ext.sh(X+'drat-trim/lrat-check',f+'.c.cnf',f+'.c.lrat')[0];ok2='s VERIFIED UNSAT' in ext.sh(X+'cake_lpr/cake_lpr',f+'.c.cnf',f+'.c.lrat')[0]
                best=dict(case=nm,card=card,k=k,lazy=lz,core=v[2],steps=v[3],hints=v[4],lits=v[5],lrat_check=ok1,cake=ok2,core_sha=hashlib.sha256(open(f+'.c.cnf','rb').read()).hexdigest())
        for e in ('.cnf','.lrat','.c.cnf','.c.lrat'):
            if os.path.exists(f+e): os.remove(f+e)
        if best and best['hints']<150000: break
    return dict(best,sec=round(time.time()-T,1)) if best else dict(case=nm,FAILED=True)
if __name__=="__main__":
    for fam in sys.argv[1:]:
        S=specs(fam);f=open(f's3_{fam}.jsonl','w');T=time.time();h=bad=n=st=co=mx=0
        with Pool(2) as P:
            for x in P.imap_unordered(one,S):
                f.write(json.dumps(x)+'\n');f.flush()
                if x.get('impossible'): continue
                n+=1
                if 'FAILED' in x or not(x['lrat_check'] and x['cake']): bad+=1;print('OPEN',x,flush=True);continue
                h+=x['hints'];st+=x['steps'];co+=x['core'];mx=max(mx,x['hints'])
        print(fam,'cases',n,'not certified',bad,'hints',h,'max',mx,'steps',st,'core clauses',co,'time',round(time.time()-T),flush=True)
