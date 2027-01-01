"""Independent check of Rooted_5(r,5) for small r.  Written from the definition only.
H on 4r+1 vertices = X0 (r+1) + C1,C2,C3 (r), all independent; Z nonempty and Z meets C1 (rename classes; Z cannot meet X0, that would finish).
Caps: x2..x5 have d <= 6,5,4,4 (+1 in Z), the others d <= 3 (+1 in Z).  Every clause besides: for z in Z the graph H-z has no equitable 4-colouring.
Nothing else: no best state, no accessibility, no |Z| least, no maximal edge set, no lemma.  Only symmetry breaking: normal vertices of a class are sorted by (Z, x2..x5)."""
import itertools as it,sys,time
from multiprocessing import Pool
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def eqparts(vs,r):
    if not vs: yield ();return
    for c in it.combinations(vs[1:],r-1):
        c=(vs[0],)+c;S=set(c)
        for p in eqparts([v for v in vs if v not in S],r): yield (c,)+p
def job(a):
    r,pl,extra=a;t0=time.time();n=4*r+1;C=[list(range(r+1))]+[list(range(r+1+i*r,r+1+i*r+r)) for i in range(3)];own={v:i for i,c in enumerate(C) for v in c}
    if any(pl.count(i)>len(C[i]) for i in range(4)): return pl,'nofit',0,0
    cnt=[0]*4;hv=[]
    for c in pl: hv.append(C[c][cnt[c]]);cnt[c]+=1
    E={};nv=0
    for u,v in it.combinations(range(n),2):
        if own[u]!=own[v]: nv+=1;E[u,v]=nv
    Z={v:nv+i+1 for i,v in enumerate(range(r+1,n))};nv+=len(Z);cap={v:3 for v in range(n)};cap.update(zip(hv,(6+extra,5+extra,4+extra,4+extra)));cl=[[Z[v] for v in C[1]]];e=lambda u,v:E.get((min(u,v),max(u,v)))
    for v in range(n):
        L=[e(u,v) for u in range(n) if e(u,v)]+([-Z[v]] if v in Z else []);k=cap[v]+(v in Z)
        if k<len(L): q=CardEnc.atmost(L,k,nv,encoding=EncType.seqcounter);nv=max(nv,q.nv);cl+=q.clauses
    for c in C:
        nm=[v for v in c if v not in hv]
        for a_,b in zip(nm,nm[1:]):                      # key(a_) >= key(b)
            eq=None
            for p,q in ([(Z[a_],Z[b])] if a_ in Z else [])+[(e(a_,h),e(b,h)) for h in hv if e(a_,h)]:
                P=[] if eq is None else [-eq];cl.append(P+[p,-q]);nv+=1;cl+= [P+[nv,p,q],P+[nv,-p,-q]];eq=nv
    S=Cadical153(bootstrap_with=cl);k=0
    for z in range(r+1,n):
        for K in eqparts([v for v in range(n) if v!=z],r): S.add_clause([-Z[z]]+[E[p] for c in K for p in it.combinations(c,2) if p in E]);k+=1
    ok=S.solve()
    if ok:                                               # verify the model from the definition
        M=set(x for x in S.get_model() if x>0);assert not any(all(E.get(p) not in M for c in K for p in it.combinations(c,2)) for z in Z if Z[z] in M for K in eqparts([v for v in range(n) if v!=z],r))
    return pl,'SAT' if ok else 'UNSAT',k,round(time.time()-t0,1)
if __name__=='__main__':
    from collections import Counter
    r=int(sys.argv[1]);ex=int(sys.argv[2]) if len(sys.argv)>2 else 0
    P=[p for p in it.product(range(4),repeat=4) if p[2]<=p[3]];can=lambda p:min(tuple(q[:2])+tuple(sorted(q[2:])) for q in (p,tuple({2:3,3:2}.get(x,x) for x in p)));P=sorted({can(p) for p in P});print(len(P),'placements')
    c=Counter();T=time.time()
    with Pool(int(sys.argv[3]) if len(sys.argv)>3 else 2) as W:
        for x in W.imap_unordered(job,[(r,p,ex) for p in P]):
            c[x[1]]+=1
            if x[1]=='SAT' and not ex: print('SAT',x,flush=True)
            if r>2: print(x,round(time.time()-T),flush=True)
    print('r',r,'extra',ex,dict(c),round(time.time()-T))
