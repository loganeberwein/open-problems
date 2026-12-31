"""a=m-2: every r, every placement (up to renaming classes), every X_0-pattern allowed by the count; certified, trimmed, checked by lrat-check and cake_lpr"""
import sys,json,os,itertools,subprocess,time,hashlib
from multiprocessing import Pool
import pat,cntm,ext,cert
from near import Near
X=ext.X
def one(t):
    m,r,l,ct=t;loc=dict(zip(range(2,m+1),l));c=m-2;ct=dict(ct);f=f'/tmp/c11/p{os.getpid()}';os.makedirs('/tmp/c11',exist_ok=True)
    def attempt(k,perm,anyacc,lim=300):
        Near.ANYACC=anyacc;N=pat.build(m,r,loc,ct,k,perm=perm)
        if N is None: return 'nofit'
        ext.cnf(N,N.cl,f+'.cnf');rc=subprocess.run([cert.CAD,'-q','--unsat','--lrat','--no-binary','-t',str(lim),f+'.cnf',f+'.lrat'],capture_output=True).returncode
        if rc!=20: return None
        v=list(map(int,ext.sh('./lrattrim',f+'.cnf',f+'.lrat',f+'.c.cnf',f+'.c.lrat')[0].split()))
        ok='c VERIFIED' in ext.sh(X+'drat-trim/lrat-check',f+'.c.cnf',f+'.c.lrat')[0] and 's VERIFIED UNSAT' in ext.sh(X+'cake_lpr/cake_lpr',f+'.c.cnf',f+'.c.lrat')[0]
        return dict(k=k,perm=perm,core=v[2],steps=v[3],hints=v[4],ok=ok,sha=hashlib.sha256(open(f+'.c.cnf','rb').read()).hexdigest()[:16])
    for k in (2,3):
        a=attempt(k,None,True,15)
        if a: return t,[a]
    out=[];seen=set()
    for perm in itertools.permutations(range(1,c+1)):
        key=tuple(sorted((perm[l[i]] if l[i]<c else 0,i) for i in range(len(l))))
        if key in seen: continue
        seen.add(key)
        for k in (2,3,4):
            a=attempt(k,perm,False)
            if a: break
        if not a: return t,[dict(FAILED=True,perm=perm)]
        out.append(a)
    return t,out
def pats(a): m,r,l=a;return [(m,r,l,tuple(sorted(ct.items()))) for ct in cntm.solve(m,cntm.bounds(m),dict(zip(range(2,m+1),l)),enum=r)]
if __name__=="__main__":
    m=int(sys.argv[1]);D=cntm.bounds(m);T=time.time()
    with Pool(2) as P:
        B=P.map(cntm.job,[(m,D,l) for l in cntm.places(m,D)],chunksize=2);J=[]
        for x in P.imap_unordered(pats,[(m,r,l) for (v,o),l in B for r in range(2,v+1)]): J+=x
        from collections import Counter
        print('m',m,'patterns by r',sorted(Counter(j[1] for j in J).items()),round(time.time()-T),flush=True)
        if len(sys.argv)>2: sys.exit()
        J.sort(key=lambda j:-j[1]);f=open(f'b1_m{m}.jsonl','w');h=0;bad=0;c=Counter();n=Counter();mx=0
        for i,(t,o) in enumerate(P.imap_unordered(one,J,chunksize=1)):
            f.write(json.dumps([t[:3],[[list(a),b] for a,b in t[3]],o])+'\n')
            for a in o:
                if a=='nofit': c['nofit']+=1;continue
                if 'FAILED' in a or not a['ok']: bad+=1;print('OPEN',t,a,flush=True);continue
                h+=a['hints'];mx=max(mx,a['hints']);c['perm' if a['perm'] else 'any',a['k']]+=1;n[t[1]]+=1
            if i%200==0: print(i,round(time.time()-T),h,flush=True)
        print('m',m,'patterns',len(J),'certificates',dict(c),'by r',sorted(n.items()),'open',bad,'total hints',h,'max',mx,'time',round(time.time()-T))
