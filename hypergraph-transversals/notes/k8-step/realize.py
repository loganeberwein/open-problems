"""Can a connected k-uniform C with m edges, tau = t = (m+1)/2, Delta<=3, D(C)=D carry traces of the given sizes,
with every pair in U 'separated' (disjoint and met by no common minimum transversal)?
Relaxation (sound for 'no'): counts per support; INFEASIBLE => configuration impossible."""
import itertools
from functools import lru_cache
from ortools.sat.python import cp_model
from exact import partitions
@lru_cache(None)
def covers(m,t):
    sets=[frozenset(x) for r in (1,2,3) for x in itertools.combinations(range(m),r)]
    full=frozenset(range(m)); out=[]
    for c in itertools.combinations(range(len(sets)),t):
        if frozenset().union(*[sets[i] for i in c])==full and all(frozenset().union(*[sets[j] for j in c if j!=i])!=full for i in c):
            out.append(c)
    return sets,out
@lru_cache(None)
def realizable(k,m,D,traces,U):
    t=(m+1)//2; sets,cov=covers(m,t); idx={s:i for i,s in enumerate(sets)}; L=len(traces)
    M=cp_model.CpModel()
    z=[M.NewBoolVar('') for _ in sets]; u=[M.NewBoolVar('') for _ in sets]; w=[M.NewIntVar(0,3*k,'') for _ in sets]
    for i,s in enumerate(sets):
        M.Add(w[i]>=u[i]); M.Add(w[i]<=3*k*u[i]); M.AddImplication(u[i],z[i])
        if len(s)>1:
            for q in itertools.combinations(s,len(s)-1): M.AddImplication(z[i],z[idx[frozenset(q)]])
    for v in range(m): M.Add(sum(w[i] for i,s in enumerate(sets) if v in s)==k)
    M.Add(sum((3-len(s))*w[i] for i,s in enumerate(sets))==D)
    for P in partitions(list(range(m)),t-1): M.AddBoolOr([z[idx[b]].Not() for b in P])
    for r in range(1,m):
        for A in itertools.combinations(range(1,m),r-1):
            A=frozenset((0,)+A); M.AddBoolOr([u[i] for i,s in enumerate(sets) if s&A and s-A])
    # a cover of size t exists
    y=[M.NewBoolVar('') for _ in sets]
    for i in range(len(sets)): M.AddImplication(y[i],u[i])
    M.Add(sum(y)<=t)
    for v in range(m): M.AddBoolOr([y[i] for i,s in enumerate(sets) if v in s])
    c=[[M.NewIntVar(0,2*k,'') for _ in range(L)] for _ in sets]; p=[[M.NewBoolVar('') for _ in range(L)] for _ in sets]
    for i,s in enumerate(sets):
        M.Add(sum(c[i])<=(3-len(s))*w[i])
        for l in range(L):
            M.Add(c[i][l]<=w[i]); M.Add(c[i][l]>=p[i][l]); M.Add(c[i][l]<=2*k*p[i][l])
        for (a,b) in U: M.Add(c[i][a]+c[i][b]<=w[i])
    for l in range(L): M.Add(sum(c[i][l] for i in range(len(sets)))==traces[l])
    # unmeetable pairs, pairwise form: h[x,y] is forced true when every support of some minimal t-cover containing
    # x and y is used; then no (x in trace a, y in trace b) for a separated pair (a,b).  Equivalent to the per-cover form.
    if U:
        pairs={}
        for cv in cov:
            for x,y in itertools.combinations(cv,2):
                if (x,y) not in pairs: pairs[(x,y)]=M.NewBoolVar('')
                M.AddBoolOr([u[j].Not() for j in cv]+[pairs[(x,y)]])
        for (x,y),h in pairs.items():
            for (a,b) in U:
                M.AddBoolOr([h.Not(),p[x][a].Not(),p[y][b].Not()])
                M.AddBoolOr([h.Not(),p[y][a].Not(),p[x][b].Not()])
    import os, json
    S=cp_model.CpSolver(); S.parameters.num_workers=int(os.environ.get('REAL_WORKERS','1'))
    S.parameters.max_time_in_seconds=float(os.environ.get('REAL_TL','120'))
    st=S.Solve(M)
    if st==cp_model.INFEASIBLE:
        lrat=None
        if os.environ.get('REAL_LRAT','0')=='1':
            S2=cp_model.CpSolver(); S2.parameters.num_workers=1; S2.parameters.check_lrat_proof=True
            S2.parameters.max_time_in_seconds=float(os.environ.get('REAL_TL','120'))
            st2=S2.Solve(M); lrat=S2.StatusName(st2)
        log=os.environ.get('REAL_LOG')
        if log:
            with open(f'{log}.{os.getpid()}','a') as f:
                f.write(json.dumps(dict(k=k,m=m,D=D,traces=list(traces),U=[list(x) for x in U],lrat_checked_status=lrat))+'\n')
    return st!=cp_model.INFEASIBLE
if __name__=='__main__':
    # sanity: Lemma 9 at k=7: (2,2,0) with D=12 realizable, (2,3) separated not
    print(realizable(7,3,12,(2,2),((0,1),)), realizable(7,3,12,(2,3),((0,1),)), realizable(7,3,12,(1,6),((0,1),)), realizable(7,3,12,(2,2,1),((0,1),(0,2),(1,2))))
    print('k8 m5 D14 (3,3,3) all sep:',realizable(8,5,14,(3,3,3),((0,1),(0,2),(1,2))))
    print('k8 m5 D17 (4,4,4) all sep:',realizable(8,5,17,(4,4,4),((0,1),(0,2),(1,2))))
