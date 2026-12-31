"""Exact minimum of D=3n-km over connected k-uniform multi-hypergraphs H, Delta<=3, m edges, tau>=(m+1)/2,
restricted to the form forced by Lemma 4.1 (splitting at a degree-3 vertex v; valid for every connected critical H with
m=2tau-1): dual points = edges of H; points 0,1,2 = edges through v; points 3..2+r = R; then blocks of the r+2
components K_i (sizes m_i, sum = m-3-r, each odd).  Every vertex of H other than v meets at most one component block.
tau>=t: no partition of the points into <=t-1 available blocks (availability downward closed)."""
import itertools, sys, time
from ortools.sat.python import cp_model
from exact import partitions
def types(m):
    out=[]
    for r in range(0,m):
        p=r+2; tot=m-3-r
        if tot<p: continue
        def comp(tot,parts,mx):
            if parts==0:
                if tot==0: yield ()
                return
            for x in range(min(mx,tot),0,-1):
                if x%2==1:
                    for rest in comp(tot-x,parts-1,x): yield (x,)+rest
        for c in comp(tot,p,tot): out.append((r,c))
    return out
def solve(k,m,r,comps,Dmax=None,workers=2,tl=None,minimize=True):
    t=(m+1)//2; base=3+r
    blocks=[]; s0=base
    for c in comps: blocks.append(list(range(s0,s0+c))); s0+=c
    blk={p:i for i,b in enumerate(blocks) for p in b}
    sets=[]
    for sz in (1,2,3):
        for s in itertools.combinations(range(m),sz):
            bs={blk[p] for p in s if p in blk}
            if len(bs)<=1: sets.append(frozenset(s))
    idx={s:i for i,s in enumerate(sets)}
    M=cp_model.CpModel()
    z=[M.NewBoolVar('') for _ in sets]; u=[M.NewBoolVar('') for _ in sets]; w=[M.NewIntVar(0,k,'') for _ in sets]
    for i,s in enumerate(sets):
        M.Add(w[i]<=k*u[i]); M.Add(w[i]>=u[i]); M.AddImplication(u[i],z[i])
        if len(s)>1:
            for q in itertools.combinations(s,len(s)-1): M.AddImplication(z[i],z[idx[frozenset(q)]])
    M.Add(w[idx[frozenset((0,1,2))]]>=1)
    for v in range(m): M.Add(sum(w[i] for i,s in enumerate(sets) if v in s)==k)
    nc=0
    for P in partitions(list(range(m)),t-1):
        if all(b in idx for b in P): M.AddBoolOr([z[idx[b]].Not() for b in P]); nc+=1
    for rr in range(1,m):
        for A in itertools.combinations(range(1,m),rr-1):
            A=frozenset((0,)+A); M.AddBoolOr([u[i] for i,s in enumerate(sets) if s&A and s-A])
    D=sum((3-len(s))*w[i] for i,s in enumerate(sets))
    if Dmax is not None: M.Add(D<=Dmax)
    if minimize: M.Minimize(D)
    S=cp_model.CpSolver(); S.parameters.num_workers=workers
    if tl: S.parameters.max_time_in_seconds=tl
    t0=time.time(); st=S.Solve(M)
    if st==cp_model.INFEASIBLE: return None,'INFEASIBLE',round(time.time()-t0,1),nc
    return round(S.ObjectiveValue()),S.StatusName(st)+(' lb=%d'%round(S.BestObjectiveBound())),round(time.time()-t0,1),nc
if __name__=='__main__':
    k,m=int(sys.argv[1]),int(sys.argv[2]); Dmax=int(sys.argv[3]) if len(sys.argv)>3 and sys.argv[3]!='-' else None
    tl=float(sys.argv[4]) if len(sys.argv)>4 else None
    best=None
    for r,c in types(m):
        res=solve(k,m,r,c,Dmax,tl=tl)
        print(f'k={k} m={m} r={r} comps={c}: minD={res[0]} {res[1]} {res[2]}s clauses={res[3]}',flush=True)
        if res[0] is not None: best=res[0] if best is None else min(best,res[0])
    print(f'== k={k} m={m}: min D over all split types = {best}',flush=True)
