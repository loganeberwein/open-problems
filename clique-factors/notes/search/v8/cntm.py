"""a=m-2 (every class except X_0 accessible), any m>=5: maximum of r under the linear conditions of the count.  D: high vertex -> bound of d+.  loc: class 0..m-3, or m-2 = X_0"""
import itertools,sys,functools
from ortools.sat.python import cp_model
def bounds(m): return {i:max(m,2*m-1-i) for i in range(2,m+1)}
@functools.lru_cache(None)
def graphs(m,q,hi):
    """maximal graphs on q normal partners (0..q-1) such that Lemma K does not finish, for a normal y whose other partners are high with bounds hi; edges at high partners are not assumed"""
    p=m-1;E=list(itertools.combinations(range(q),2));ok=[]
    base=[p]+[p-(d-2) for d in hi]                       # y ; high x: d_H<=d-1, one neighbour is y -> at most d-2 leaving edges
    for k in range(len(E),-1,-1):
        for G in itertools.combinations(E,k):
            S=set(G)
            if any(S<=T for T in ok): continue
            fr=sorted(base+[2+sum(v in e for e in G) for v in range(q)])
            if all(f>=i+1 for i,f in enumerate(fr)): continue       # finish
            ok.append(S)
    return [tuple(sorted(S)) for S in ok]
def solve(m,D,loc,cap=200,tl=60,detail=False,fix=None,R=None,noK=False,enum=None):
    c=m-2;M=cp_model.CpModel();N=lambda hi=cap,n='':M.NewIntVar(0,hi,n);r=N(n='r');M.Add(r>=2);I=range(c)
    H={i:[x for x in D if loc[x]==i] for i in I};HB=[x for x in D if loc[x]==c];A=[x for i in I for x in H[i]]
    Y={};adj={(i,j):[] for i in I for j in I if i!=j};s={x:[] for x in A};ct={}
    for t in itertools.product(*[[0]+H[i] for i in I]):
        nor=[i for i in I if t[i]==0];hi=tuple(sorted(D[x] for x in t if x));GG=[tuple(itertools.combinations(range(len(nor)),2))] if noK else graphs(m,len(nor),hi)
        if not GG: ct[t]=0;continue
        vs=[N() for _ in GG];ct[t]=sum(vs)
        for G,v in zip(GG,vs):
            Y[t,G]=v
            for a,b in G: adj[nor[a],nor[b]].append(v);adj[nor[b],nor[a]].append(v)
            for x in t:
                if x: s[x].append(v)
    y=sum(Y.values());M.Add(y+len(HB)==r+1);s={x:sum(s[x]) for x in A};out={};e={}
    U={(j,i):N() for j in I for i in I if i!=j};T=[N() for _ in I];a={(x,h):M.NewBoolVar('') for x in A for h in HB}
    for x in A:
        i=loc[x];o=M.NewBoolVar('');out[x]=o;M.Add(s[x]==0).OnlyEnforceIf(o);M.Add(s[x]>=1).OnlyEnforceIf(o.Not());nb=s[x]+sum(a[x,h] for h in HB);e[x]={j:N() for j in I if j!=i};tot=nb+sum(e[x].values())
        M.Add(tot<=D[x]);M.Add(tot<=D[x]-1).OnlyEnforceIf(o.Not())
        for j in e[x]: M.Add(e[x][j]>=1).OnlyEnforceIf(o.Not())
        two=M.NewBoolVar('');M.Add(s[x]!=2).OnlyEnforceIf(two.Not());M.Add(nb>=3).OnlyEnforceIf(two)
    for h in HB: M.Add(sum(a[x,h] for x in A)<=D[h]-1)
    for i in I:
        P=y-sum(s[x] for x in H[i]);M.Add(P+T[i]+sum(U[i,j] for j in I if j!=i)+len(H[i])==r);M.Add(T[i]+sum(out[x] for x in H[i])>=1)
        for h in HB: M.Add(T[i]+sum(a[x,h] for x in H[i])>=1)
        for j in I:
            if j!=i: M.Add(P-sum(adj[i,j])<=2*U[j,i]+sum(e[x][i] for x in H[j]))
    if fix is not None:
        M.Add(r==R)
        for t,v in ct.items(): M.Add(v==fix.get(t,0))
    if enum:                                     # all vectors (number of normal y of each partner type) that are feasible for this r
        M.Add(r==enum);T_=[t for t in ct if not isinstance(ct[t],int)];cv={t:N(enum+1) for t in T_}
        for t in T_: M.Add(cv[t]==ct[t])
        sols=[];S=cp_model.CpSolver();S.parameters.num_workers=1
        while S.Solve(M) in (2,4):
            z={t:S.Value(cv[t]) for t in T_};sols.append({t:v for t,v in z.items() if v});ne=[]
            for t in T_:
                a_=M.NewBoolVar('');b_=M.NewBoolVar('');M.Add(cv[t]>=z[t]+1).OnlyEnforceIf(a_);M.Add(cv[t]<=z[t]-1).OnlyEnforceIf(b_);ne+=[a_,b_]
            M.AddBoolOr(ne)
            if len(sols)>5000: break
        return sols
    M.Maximize(r);S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=tl;st=S.Solve(M)
    if st==3: return 0,True
    if detail and st in(2,4): print({k:S.Value(v) for k,v in Y.items() if S.Value(v)},'U',{k:S.Value(v) for k,v in U.items() if S.Value(v)},'T',[S.Value(v) for v in T],'e',{x:{j:S.Value(v) for j,v in e[x].items()} for x in A})
    return int(round(S.BestObjectiveBound())),st==4
def places(m,D):
    c=m-2;K=sorted(D);seen=set()
    for t in itertools.product(range(c+1),repeat=len(K)):
        k=[];q={c:c}
        for v in t:
            if v not in q: q[v]=len(q)-1
            k.append(q[v])
        # equal bounds of the last two high vertices: symmetric
        k=tuple(k);
        if k in seen: continue
        seen.add(k)
        if D[K[-1]]==D[K[-2]]:
            t2=list(t);t2[-1],t2[-2]=t2[-2],t2[-1];q={c:c};k2=[]
            for v in t2:
                if v not in q: q[v]=len(q)-1
                k2.append(q[v])
            if tuple(k2) in seen and tuple(k2)!=k: continue
        yield dict(zip(K,k))
def job(a): m,D,l=a;return solve(m,D,l),tuple(l.values())
if __name__=="__main__":
    from multiprocessing import Pool
    from collections import Counter
    for m in map(int,sys.argv[1:]):
        D=bounds(m)
        with Pool(2) as P: R=sorted(P.map(job,[(m,D,l) for l in places(m,D)],chunksize=2),reverse=True)
        print('m',m,D,'placements',len(R),'max r',R[0][0],'not optimal',sum(not o for (v,o),_ in R));print(Counter(v for (v,o),_ in R));print([(v,t) for (v,o),t in R if v>=R[0][0][0]-2][:30],flush=True)
