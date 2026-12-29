"""Independent count for a=m-2 from 1.1-1.4 (opt K: also Lemma K when y has high partners)."""
import itertools as it,sys,time
from ortools.sat.python import cp_model as cp
from multiprocessing import Pool
def solve(a):
    m,pl,K=a; H=range(2,m+1); D={i:max(m,2*m-1-i) for i in H}; C=range(1,m-1); pl=dict(zip(H,pl)); M=cp.CpModel(); N=60; iv=lambda h=N:M.NewIntVar(0,h,'')
    r=iv(); h0=[h for h in H if pl[h]==0]; Hi={i:[h for h in H if pl[h]==i] for i in C}; P={i:iv() for i in C}; T={i:iv() for i in C}; U={(i,j):iv() for i in C for j in C if i!=j}; ys=[]
    for t in it.product(*[[0]+Hi[i] for i in C]):
        nn=[i for i in C if t[i-1]==0]; pr=list(it.combinations(nn,2)); hs=[x for x in t if x]
        for q in range(len(pr)+1):
            for g in it.combinations(pr,q):
                d=[sum(i in e for e in g) for i in nn]
                if not hs or K:
                    free=sorted([2+x for x in d]+[m-1]+[max(0,m-1-(D[x]-2)) for x in hs])
                    if all(f>=i+1 for i,f in enumerate(free)): continue
                ys.append((t,set(g),iv()))
    M.Add(sum(v for *_,v in ys)+len(h0)==r+1); e={};g={};pos={}
    A=[h for h in H if pl[h]]; s={h:sum(v for t,_,v in ys if h in t) for h in A}
    for h in A:
        p=pos[h]=M.NewBoolVar('');z=M.NewBoolVar('');M.Add(s[h]>=1).OnlyEnforceIf(p);M.Add(s[h]==0).OnlyEnforceIf(p.Not());M.AddImplication(p,z.Not())
        for j in C:
            if j!=pl[h]: e[h,j]=iv(2*m);M.Add(e[h,j]>=1).OnlyEnforceIf(p)
        g[h]={x:M.NewBoolVar('') for x in h0};n=s[h]+sum(g[h].values());M.Add(n+sum(e[h,j] for j in C if j!=pl[h])<=D[h]-1+z)
        two=M.NewBoolVar('');M.Add(s[h]!=2).OnlyEnforceIf(two.Not());M.Add(n>=3).OnlyEnforceIf(two)
    for i in C:
        M.Add(P[i]==sum(v for t,_,v in ys if t[i-1]==0));M.Add(P[i]+T[i]+sum(U[i,j] for j in C if j!=i)+len(Hi[i])==r)
        for j in C:
            if j!=i: M.Add(P[i]-sum(v for t,G,v in ys if (min(i,j),max(i,j)) in G)<=2*U[j,i]+sum(e[h,i] for h in Hi[j]))
        o=M.NewBoolVar('');M.Add(T[i]>=1).OnlyEnforceIf(o);M.AddBoolOr([o]+[pos[h].Not() for h in Hi[i]])
        for x in h0: M.AddBoolOr([o]+[g[h][x] for h in Hi[i]])
    M.Maximize(r);S=cp.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=120;st=S.Solve(M)
    return int(S.ObjectiveValue()) if st==cp.OPTIMAL else -1 if st==cp.INFEASIBLE else 1000+int(S.BestObjectiveBound())
def places(m):
    seen=set()
    for pl in it.product(range(m-1),repeat=m-1):
        k=(tuple(x==0 for x in pl),tuple(sorted(tuple(i for i,q in enumerate(pl) if q==c) for c in range(1,m-1))))
        if k not in seen: seen.add(k); yield pl
if __name__=='__main__':
    for m in (5,6):
        L=list(places(m))
        for K in (False,True):
            t=time.time()
            with Pool(2) as p: v=p.map(solve,[(m,x,K) for x in L],chunksize=2)
            print(f"m={m} {'with Lemma K for high partners too' if K else '1.1-1.4 only'}: {len(L)} placements, max r={max(v)}, tally {sorted((x,v.count(x)) for x in set(v))[-5:]} {time.time()-t:.0f}s",flush=True)
