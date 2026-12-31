# rooted statement: CEGAR -> core minimisation -> trimmed LRAT, one file set per case
import sys,itertools,os,subprocess,time,json
sys.path.insert(0,'.')
from rooted import cegar
CAD=__import__('os').environ.get('CADICAL','cadical')
def solve(cl,nv,name,seed):
    with open(name+'.t.cnf','w') as f:
        f.write(f"p cnf {nv} {len(cl)}\n");f.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
    r=subprocess.run([CAD,'-q','--lrat','--no-binary',f'--seed={seed}',name+'.t.cnf',name+'.t.lrat'],capture_output=True);assert r.returncode==20,r
    steps={};last=None
    for l in open(name+'.t.lrat'):
        t=l.split()
        if t[1]=='d': continue
        i=int(t[0]);z=t.index('0',1);steps[i]=(t[1:z],[int(x) for x in t[z+1:-1]]);last=i
        if z==1: break
    if last is None: raise Exception('empty')
    use=set();st=[last]
    while st:
        i=st.pop()
        if i in use: continue
        use.add(i)
        if i in steps: st+=[abs(h) for h in steps[i][1]]
    return steps,use
def run(a):
    r,m,pat,out,rounds=a;t0=time.time();R=cegar(r,m,pat)
    if R is None: return pat,None
    assert R[0]=='UNSAT',R
    _,it,ns,_,cl,tag,inv,(n,classes,bd,col,*_)=R;nv=len(inv)-1
    name=os.path.join(out,f"r{r}_m{m}_"+''.join('BVC'[c] if m==4 else str(c) for c in pat));best=None
    for k in range(rounds):
        steps,use=solve(cl,nv,name,k);core=sorted(i for i in use if i<=len(cl));sz=sum(len(steps[i][1]) for i in use if i in steps)
        if best is None or sz<best[0]:
            ren={i:j+1 for j,i in enumerate(core)}
            for i in sorted(i for i in use if i in steps): ren[i]=len(ren)+1
            last={}
            for i in sorted(use):
                if i in steps:
                    for h in steps[i][1]: last[h]=i
            dele={}
            for h,i in last.items(): dele.setdefault(i,[]).append(ren[h])
            L=[]
            for i in sorted(use):
                if i in steps:
                    L.append(f"{ren[i]} {' '.join(steps[i][0]+['0']+[str(ren[h]) for h in steps[i][1]])} 0\n")
                    if i in dele and steps[i][0]: L.append(f"{ren[i]} d {' '.join(map(str,sorted(dele[i])))} 0\n")
            best=(sz,[cl[i-1] for i in core],[tag[i-1] for i in core],L,sum(i in steps for i in use))
        cl=[cl[i-1] for i in core];tag=[tag[i-1] for i in core]
    sz,cl,tag,L,ns=best
    with open(name+'.cnf','w') as f:
        f.write(f"p cnf {nv} {len(cl)}\n");f.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
    open(name+'.lrat','w').writelines(L)
    json.dump(dict(r=r,m=m,pattern_x2_x3_x4=pat,classes=classes,bound=bd,vars=inv[1:],clauses=tag),open(name+'.json','w'))
    for x in ('.t.cnf','.t.lrat'): os.remove(name+x)
    return pat,dict(clauses=len(cl),steps=ns,hints=sz,bytes=os.path.getsize(name+'.lrat'),sec=round(time.time()-t0))
if __name__=="__main__":
    from multiprocessing import Pool
    r,m,out,rounds=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]);os.makedirs(out,exist_ok=True)
    P=[t for t in itertools.product(range(3),repeat=3) if t[1]<=t[2]]
    with Pool(2) as pool:
        for p,x in pool.imap_unordered(run,[(r,m,p,out,rounds) for p in P],chunksize=1): print(r,p,x,flush=True)
