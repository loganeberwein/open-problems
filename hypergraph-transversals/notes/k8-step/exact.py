"""Exact minimum of D = 3n - km over CONNECTED k-uniform multi-hypergraphs with Delta<=3, m edges, tau >= t.
Dual: points = edges, each vertex = a support set of size<=3, w_s = number of vertices with support s.
tau >= t  <=>  no t-1 supports cover the points.  z_s = "s available", downward closed (subsets of a support
never help a cover more than the support), so it suffices to forbid every set partition of [m] into
<= t-1 blocks of size <= 3 with all blocks available.  Connectivity: for every cut A, some used support crosses A.
Every constraint is exact, so OPTIMAL = true minimum."""
import itertools, sys
from ortools.sat.python import cp_model
def partitions(pts, maxb, maxs=3):
    if not pts: yield []; return
    if maxb == 0: return
    f, rest = pts[0], pts[1:]
    for r in range(0, min(maxs-1, len(rest))+1):
        for c in itertools.combinations(rest, r):
            left = [p for p in rest if p not in c]
            for P in partitions(left, maxb-1, maxs): yield [frozenset((f,)+c)] + P
def mind(k, m, t, conn=True, workers=2, tl=None):
    sets=[frozenset(x) for r in (1,2,3) for x in itertools.combinations(range(m), r)]
    idx={s:i for i,s in enumerate(sets)}
    M=cp_model.CpModel()
    z=[M.NewBoolVar('') for _ in sets]; u=[M.NewBoolVar('') for _ in sets]; w=[M.NewIntVar(0,k,'') for _ in sets]
    for i,s in enumerate(sets):
        M.Add(w[i] <= k*u[i]); M.Add(w[i] >= u[i]); M.AddImplication(u[i], z[i])
        if len(s)>1:
            for q in itertools.combinations(s, len(s)-1): M.AddImplication(z[i], z[idx[frozenset(q)]])
    for v in range(m): M.Add(sum(w[i] for i,s in enumerate(sets) if v in s) == k)
    nc=0
    for P in partitions(list(range(m)), t-1):
        M.AddBoolOr([z[idx[b]].Not() for b in P]); nc+=1
    if conn:
        for r in range(1, m):
            for A in itertools.combinations(range(1, m), r-1):
                A=frozenset((0,)+A)
                M.AddBoolOr([u[i] for i,s in enumerate(sets) if s & A and s - A])
    # symmetry: point 0 has the lowest index; weak, skip
    M.Minimize(sum((3-len(s))*w[i] for i,s in enumerate(sets)))
    S=cp_model.CpSolver(); S.parameters.num_workers=workers
    if tl: S.parameters.max_time_in_seconds=tl
    st=S.Solve(M)
    if st==cp_model.INFEASIBLE: return None, 'INF', nc
    return round(S.ObjectiveValue()), S.StatusName(st), (nc, [(tuple(sorted(s)),S.Value(w[i])) for i,s in enumerate(sets) if S.Value(w[i])])
if __name__=='__main__':
    ks=eval(sys.argv[1]); ms=eval(sys.argv[2])
    for k in ks:
        for m in ms:
            d,st,info=mind(k,m,(m+1)//2)
            print(f'k={k} m={m} tau>={(m+1)//2} connected: minD={d} {st} clauses={info[0] if isinstance(info,tuple) else info}',flush=True)
            if len(sys.argv)>3: print('   ',info[1])
