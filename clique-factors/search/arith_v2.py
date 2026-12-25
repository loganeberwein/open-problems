# LP/CP check of the counting in the all-r proof (m=4): value bounds only, no partition clauses. Expect INFEASIBLE for every r>=3, every placement.
import itertools,sys
from ortools.sat.python import cp_model
def run(r,pat):
    X0=list(range(r+1));V=list(range(r+1,2*r+1));X2=list(range(2*r+1,3*r+1));C=[X0,V,X2];u=[0]*3;H=[]
    for c in pat:
        if u[c]>=len(C[c]): return 'IMPOSSIBLE'
        H.append(C[c][u[c]]);u[c]+=1
    x2,x3,x4=H;B=X0+X2;M=cp_model.CpModel();E={(z,y):M.NewBoolVar('') for z in V for y in B};S={k:M.NewBoolVar('') for k in E};Z={z:M.NewBoolVar('') for z in V}
    M.AddBoolOr(list(Z.values()));bd=lambda v:{x2:4,x3:3,x4:3}.get(v,2)
    for y in B:
        so=M.NewBoolVar('');M.Add(sum(S[z,y] for z in V)==so);M.Add(sum(E[z,y] for z in V)>=2-so);M.Add(sum(E[z,y] for z in V)<=bd(y))
        for z in V: M.AddImplication(S[z,y],E[z,y])
    if x2 in B: M.Add(sum(S[z,x2] for z in V)==0)
    for z in V:
        N=sum(E[z,y] for y in B);s=sum(S[z,y] for y in B);M.Add(N<=bd(z)+Z[z]);M.Add(s==0).OnlyEnforceIf(Z[z])
        hs=[S[z,h] for h in (x3,x4) if h in B]
        if z not in H:
            M.Add(N+s<=3)
            for h in hs: M.Add(h==0) if False else M.AddBoolAnd([h.Not()])
        elif z in (x3,x4): M.Add(N+s<=4+sum(hs))
        elif len(hs)==2: M.Add(N+s<=7)
        else: M.Add(N+s<=5+sum(hs))
    s=cp_model.CpSolver();s.parameters.num_workers=1;s.parameters.max_time_in_seconds=60
    return s.StatusName(s.Solve(M))
from collections import Counter
for r in range(2,9): print(r,dict(Counter(run(r,p) for p in itertools.product(range(3),repeat=3))),flush=True)
