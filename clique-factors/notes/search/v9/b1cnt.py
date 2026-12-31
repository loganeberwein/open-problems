"""m=5, three accessible classes (0,1,2), B = X_0 independent of size r+1.  max r over all placements of the high vertices, by counting (see text)."""
import itertools
from ortools.sat.python import cp_model
def solve(D,loc,cap=60,detail=False,extra=True):
    M=cp_model.CpModel();N=lambda hi=cap,n='':M.NewIntVar(0,hi,n);r=N(n='r');M.Add(r>=2)
    H={i:[x for x in D if loc[x]==i] for i in range(3)};HB=[x for x in D if loc[x]==3];A=[x for i in H for x in H[i]]
    c={t:N(n=f'c{t}') for t in itertools.product(*[[0]+H[i] for i in range(3)])};Y=sum(c.values());M.Add(Y+len(HB)==r+1)
    s={x:sum(v for t,v in c.items() if x in t) for x in A};out={};e={};Nx={}
    U={(j,i):N() for j in range(3) for i in range(3) if i!=j};T=[N() for _ in range(3)];adj={}
    for t,v in c.items():
        hp=[x for x in t if x]
        for i,j in itertools.combinations(range(3),2):
            if t[i]==0==t[j]:
                w=N();adj[t,i,j]=w
                if not hp or (len(hp)==1 and D[hp[0]]<=5): M.Add(w==0)
    a={(x,h):M.NewBoolVar('') for x in A for h in HB}
    for x in A:
        i=loc[x];o=M.NewBoolVar('');out[x]=o;M.Add(s[x]==0).OnlyEnforceIf(o);M.Add(s[x]>=1).OnlyEnforceIf(o.Not())
        nb=s[x]+sum(a[x,h] for h in HB);Nx[x]=nb;oth=[j for j in range(3) if j!=i];e[x]={j:N() for j in oth}
        M.Add(nb+sum(e[x].values())<=D[x]);M.Add(nb+sum(e[x].values())<=D[x]-1).OnlyEnforceIf(o.Not())
        for j in oth: M.Add(e[x][j]>=1).OnlyEnforceIf(o.Not())
        two=M.NewBoolVar('');M.Add(s[x]!=2).OnlyEnforceIf(two.Not());M.Add(nb>=3).OnlyEnforceIf(two)
    for i in range(3):
        P=Y-sum(s[x] for x in H[i]);oth=[j for j in range(3) if j!=i]
        M.Add(P+T[i]+sum(U[i,j] for j in oth)+len(H[i])==r);M.Add(T[i]+sum(out[x] for x in H[i])>=1)
        for h in HB: M.Add(T[i]+sum(a[x,h] for x in H[i])>=1)
        for j in oth: M.Add(P-sum(w for (t,p,q),w in adj.items() if {p,q}=={i,j})<=2*U[j,i]+sum(e[x][i] for x in H[j]))
    for t in c:
        L=[w for (q,i,j),w in adj.items() if q==t]
        if L: M.Add(sum(L)<=c[t])
    M.Maximize(r);S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=60;st=S.Solve(M)
    if st==3: return 0
    v=int(S.BestObjectiveBound())
    if detail: print(v,{t:S.Value(q) for t,q in c.items() if S.Value(q)},'U',{k:S.Value(q) for k,q in U.items()},'T',[S.Value(q) for q in T],'e',{x:{j:S.Value(q) for j,q in e[x].items()} for x in A})
    return v
def places(D):
    seen=set()
    for t in itertools.product(range(4),repeat=len(D)):
        k=[];m={3:3}
        for q in t:
            if q not in m: m[q]=len(m)-1
            k.append(m[q])
        if tuple(k) in seen: continue
        seen.add(tuple(k));yield dict(zip(sorted(D),k))
if __name__=="__main__":
    for D in ({2:7},{2:7,3:6},{2:7,3:6,4:5,5:5},{2:8,3:7},{2:9,3:8}):
        R=sorted(((solve(D,l),tuple(l.values())) for l in places(D)),reverse=True);print(D,'max r',R[0][0],R[:12],'positive',sum(v>0 for v,_ in R),'of',len(R),flush=True)
