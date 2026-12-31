"""Soundness test of ta5.model (a=2) and b1cnt (a=3): states of genuine counterexamples under raised bounds must satisfy the integer program (Lemma K switched off, since r-1 may fail there)."""
import sys,itertools,random,time
from near import Near
from best import placements
from ortools.sat.python import cp_model
from multiprocessing import Pool
import ta5,ta2,re
src=open('ta6.py').read().replace("dl[a[1]]+dl[b[1]]<=4: continue","False: continue").split('if __name__')[0]
T5={};exec(compile(src,'ta5nk','exec'),T5)
def analyse(r,hp,bd,Zs,E):
    n=4*r+1;C=[list(range(r+1))]+[list(range(r+1+i*r,r+1+(i+1)*r)) for i in range(3)];col={v:i for i,c in enumerate(C) for v in c}
    used=[0]*4;H=[]
    for c in hp: H.append(C[c][used[c]]);used[c]+=1
    adj={v:set() for v in range(n)}
    for a,b in E: adj[a].add(b);adj[b].add(a)
    m1=any(col[z]==1 for z in Zs);m2=any(col[z]==2 for z in Zs);conf='star' if m1 and m2 else 'WV'
    nm={1:'V',2:'W',0:'B',3:'B'};loc={i+2:nm[c] for i,c in enumerate(hp)};B=[v for v in range(n) if col[v] in (0,3)];Bs=set(B)
    HB=[i for i in loc if loc[i]=='B'];hv={i:H[i-2] for i in loc};EE=tuple((a,b) for a,b in itertools.combinations(HB,2) if hv[b] in adj[hv[a]])
    leaf={i:sum(1 for y in adj[hv[i]]&Bs if y not in H) for i in HB};s=sum(1 for y in B if y not in H and not adj[y]&Bs)
    return conf,loc,EE,leaf,s
def job(t):
    r,hp,bd,seed=t;N=Near(r,5,2,hp,bd)
    if not N.ok: return t,'IMP',None,None
    D=dict(zip(range(2,2+len(bd)),(b+1 for b in bd)))
    N.prepare(3);rng=random.Random(seed)
    R=N.run(40,seed=seed+17,assume=[rng.choice((1,-1))*N.var[k] for k in rng.sample(sorted(N.var),3)] if seed else ())
    if R[0]!='COUNTEREXAMPLE': return t,R[0],None,None
    conf,loc,E,leaf,s=analyse(r,hp,bd,R[2],R[3]);T5['D'].clear();T5['D'].update(D);st=T5['status'](tuple(leaf),E,leaf,s)
    if st is None: return t,'NOSTATUS',(conf,loc,E,leaf,s),R
    M,rv=T5['model'](loc,conf,E,leaf,s,False,st);M.Add(rv==r);S=cp_model.CpSolver();S.parameters.num_workers=1
    return t,'OK' if S.Solve(M) in (2,4) else 'REJECTED',(conf,''.join(loc.values()),E,tuple(leaf.values()),s,[k for k in st if st[k]]),R
if __name__=="__main__":
    bds=eval(sys.argv[1]);J=[(r,hp,bd,sd) for r in eval(sys.argv[2]) for bd in bds for a,hp in placements(5,len(bd),()) if a==2 for sd in range(int(sys.argv[3]))]
    random.Random(1).shuffle(J);from collections import Counter;c=Counter();kinds=Counter();T=time.time()
    with Pool(2) as P:
        for t,o,info,R in P.imap_unordered(job,J):
            c[o]+=1
            if o in('OK','REJECTED'): kinds[info[:2]]+=1
            if o in ('REJECTED','NOSTATUS'): print(t,o,info,R[2:],flush=True)
            if time.time()-T>float(sys.argv[4]): P.terminate();break
    print(c,len(kinds),kinds)
