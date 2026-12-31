"""reduced suite: only the cases that sections 1-3 leave, with the proved facts of the state as clauses; for every case the encoding with the fewest trimmed hints; every trimmed proof is checked by lrat-check and cake_lpr"""
import sys,json,os,itertools,subprocess,time,hashlib
from multiprocessing import Pool
import cert,certall,ext,facts,fixb
from near import Near
from best import placements
X=ext.X;BD=(6,5,4,4)
def specs(fam):
    P=list(placements(5,4,(2,3)))
    if fam=='r23': return [('P',r,a,hp) for r in (3,2) for a,hp in P]
    if fam=='r4a3': return [('P',4,a,hp) for a,hp in P if a==3]
    if fam=='r4a2': return [('P',4,a,hp) for a,hp in P if a==2]
    if fam=='r4a1': return [('P',4,a,hp) for a,hp in P if a==1 and (hp==(1,1,1,1) or (hp[0]==1 and 1 not in hp[1:]))]
    if fam=='a3':      # count of section 2, all orders of the accessible classes
        import b1cnt;D={2:7,3:6,4:5,5:5};S=set()
        for l in b1cnt.places(D):
            v=b1cnt.solve(D,l);t=tuple(l.values())
            for pm in itertools.permutations((1,2,3)):
                h=tuple(0 if c==3 else pm[c] for c in t)
                if h[2]<=h[3]: S|={('P',r,3,h) for r in range(5,v+1)}
        return sorted(S,key=lambda s:(-s[1],s))
    if fam=='a2': return sorted([s[:6]+(s[7],) for s in certall.specs('a2struct')],key=lambda t:-t[1])
def build(sp,cf):
    k,order,f=cf
    if sp[0]=='B': return fixb.build(*sp[1:6],k,sp[6],f,order='A'),[]
    N=Near(sp[1],5,sp[2],sp[3],BD,order=order)
    if not N.ok: return None,[]
    N.prepare(k)
    if f and sp[2]==3: N.cl+=facts.facts3(N,('21',))
    if f and sp[2]==1: N.cl+=facts.facts1(N)
    return N,None
def configs(sp):
    if sp[0]=='B': return [(4,'A',True),(4,'A',False),(3,'A',True)]
    if sp[2]==3: return [(3,'S9',True),(3,True,True),(4,'S9',True)]
    if sp[2]==1: return [(4,'S9',True),(4,True,True)]
    return [(4,True,False),(4,'S9',False)]
def one(sp):
    best=None;nm=cert.name(sp);T=time.time();os.makedirs('/tmp/c10',exist_ok=True)
    for i,cf in enumerate(configs(sp)):
        if sp[1]>=6 and i and best: 
            if best['hints']<400000: break
        N,lz=build(sp,cf)
        if N is None: return dict(case=nm,impossible=True)
        cl=N.cl
        if lz is None and sp[1]<=4:
            R=N.run(600.)
            if R[0]!='UNSAT': continue
            cl=cl+[N.clauseF(x[1],x[2]) if x[0]=='F' else N.clauseS(x[1],x[2]) for x in N.lazy]
        f=f'/tmp/c10/{nm}_{i}';ext.cnf(N,cl,f+'.cnf');r=subprocess.run([cert.CAD,'-q','--unsat','--lrat','--no-binary','-t','600',f+'.cnf',f+'.lrat'],capture_output=True).returncode
        if r==20:
            v=list(map(int,ext.sh('./lrattrim',f+'.cnf',f+'.lrat',f+'.c.cnf',f+'.c.lrat')[0].split()))
            if best is None or v[4]<best['hints']:
                a=ext.sh(X+'drat-trim/lrat-check',f+'.c.cnf',f+'.c.lrat')[0];b=ext.sh(X+'cake_lpr/cake_lpr',f+'.c.cnf',f+'.c.lrat')[0]
                best=dict(case=nm,conf=[str(c) for c in cf],clauses=len(cl),core=v[2],steps=v[3],hints=v[4],lits=v[5],lrat_check='c VERIFIED' in a,cake='s VERIFIED UNSAT' in b,core_sha=hashlib.sha256(open(f+'.c.cnf','rb').read()).hexdigest())
        for e in ('.cnf','.lrat','.c.cnf','.c.lrat'):
            if os.path.exists(f+e): os.remove(f+e)
    return best and dict(best,sec=round(time.time()-T,1)) or dict(case=nm,FAILED=True)
if __name__=="__main__":
    for fam in sys.argv[1:]:
        S=specs(fam);f=open(f's2_{fam}.jsonl','w');T=time.time();h=n=bad=0
        with Pool(2) as P:
            for x in P.imap_unordered(one,S): f.write(json.dumps(x)+'\n');f.flush();h+=x.get('hints',0);n+=1;bad+=('FAILED' in x) or not(x.get('impossible') or (x['lrat_check'] and x['cake']))
        print(fam,n,'cases, not certified:',bad,'hints',h,'time',round(time.time()-T),flush=True)
