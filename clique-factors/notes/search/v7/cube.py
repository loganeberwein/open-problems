"""Case split for ex.py: number of neighbours of each high vertex in each class of B (with the order N2 these neighbours are the first ones, for the first high vertex exactly).
Free classes (interchangeable) are ordered by the number of neighbours of x2, then x3 on ties."""
from ex import *
from multiprocessing import Pool
def split(c,lab,L,g):
    """split the subcase (lab, L) on the neighbourhood in B of the g-th distinguished vertex"""
    Bc=[0]+list(range(c.a+1,c.p));x=c.D[g];S=set(L);opts=[]
    for cc in Bc:
        if c.col[x]==cc: opts.append([[]]);continue
        N=c.norm[cc];hi=[v for v in c.C[cc] if v not in N and (c.var[v,x] not in S and -c.var[v,x] not in S)];o=[]
        fixed=[1 if c.var[v,x] in S else 0 for v in c.C[cc] if v not in N and v not in hi]
        prev=[q for q in range(g) if c.col[c.D[q]]!=cc]
        for mask in itertools.product((1,0),repeat=len(N)):
            if any(mask[i+1]>mask[i] and all((c.var[N[i],c.D[q]] in S)==(c.var[N[i+1],c.D[q]] in S) for q in prev) for i in range(len(N)-1)): continue
            for mh in itertools.product((1,0),repeat=len(hi)):
                o.append([c.var[v,x] if b else -c.var[v,x] for v,b in zip(N+hi,mask+mh)])
        opts.append(o)
    F=[Bc.index(q) for q in c.free];res=[]
    for ch in itertools.product(*opts):
        key=tuple(tuple(int(l>0) for l in o) for o in ch);b=c.bd[g] if g<len(c.bd) else c.m-2
        if b is not None and sum(map(sum,key))>b+(1<=c.col[x]<=c.a): continue
        nl=lab+(key,)
        if any(tuple(k[i] for k in nl)<tuple(k[j] for k in nl) for i,j in zip(F,F[1:])): continue
        res.append((nl,L+[l for o in ch for l in o]))
    return res
def work(j):
    """one subcase (label, literals, depth): solve, or split further when it takes longer than lim"""
    r,m,a,hp,bd,lab,L,lim,images=j;c=Case(r,m,a,hp,bd);c.bd=bd;t0=time.time()
    deep=len(lab)>=len(c.D)
    R=c.run(1e9 if deep else lim,seed=hash(lab)%10**6,images=images,assume=L)
    sub=split(c,lab,L,len(lab)) if R[0]=='TIMEOUT' else []
    return j,(R[0],)+tuple(R[1:4]),sub,round(time.time()-t0,1)
def solve(pool,r,m,a,hp,bd,lim=25,images=100):
    """complete run of one placement; returns (verdict, leaves, cpu seconds)"""
    c=Case(r,m,a,hp,bd)
    if not c.ok: return 'IMPOSSIBLE',0,0
    c.bd=bd;todo=[(r,m,a,hp,bd,lab,L,lim,images) for lab,L in split(c,(),[],0)];leaves=0;cpu=0
    while todo:
        nxt=[]
        for j,R,sub,t in pool.imap_unordered(work,todo,chunksize=1):
            cpu+=t
            if R[0]=='COUNTEREXAMPLE': return 'COUNTEREXAMPLE',R,cpu
            if R[0]=='UNSAT': leaves+=1
            nxt+=[(r,m,a,hp,bd,lab,L,lim,images) for lab,L in sub]
        todo=nxt
    return 'UNSAT',leaves,round(cpu)
def places(m,a,h):
    out=[]
    for hp in itertools.product(range(m-1),repeat=h):
        nxt=a+1;ok=True
        for c in hp:
            if c>nxt: ok=False
            if c==nxt: nxt+=1
        if ok: out.append(hp)
    return out
