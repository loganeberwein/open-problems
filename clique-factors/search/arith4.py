# m=4, state with a=2 in a minimal counterexample (r minimal): structural constraints + lazy equitable partitions. CP-SAT.
import sys,itertools,random,time
from ortools.sat.python import cp_model
sys.path.insert(0,'.')
from rooted import setup,equi
def run(r,pat,limit,seed=1):
    random.seed(seed);st=setup(r,4,pat)
    if st is None: return 'IMPOSSIBLE'
    n,classes,bd,col=st;X0,V,X2=classes;B=X0+X2;hi={v for v in range(n) if bd[v]>3}
    M=cp_model.CpModel();e={}
    for a,b in itertools.combinations(range(n),2):
        if col[a]!=col[b]: e[a,b]=e[b,a]=M.NewBoolVar(f'e{a}_{b}')
    Z={v:M.NewBoolVar(f'z{v}') for v in V};M.AddBoolOr(list(Z.values()))
    for y in B:
        M.Add(sum(e[y,x] for x in range(n) if (y,x) in e)<=bd[y]-1);M.AddBoolOr([e[y,z] for z in V])
    for z in V: M.Add(sum(e[z,y] for y in B)<=bd[z]-1+Z[z])
    s={}
    for y in B:
        for z in V:
            t=s[z,y]=M.NewBoolVar('');M.AddImplication(t,e[z,y])
            for x in V:
                if x!=z: M.AddImplication(t,e[x,y].Not())
            M.AddBoolOr([t,e[z,y].Not()]+[e[x,y] for x in V if x!=z])
        # half count, summed over y: gives the LP the counting argument
        so=M.NewBoolVar('');M.Add(sum(s[z,y] for z in V)==so);M.Add(sum(e[z,y] for z in V)>=2-so)
    for z in V:
        for y in X0: M.AddImplication(Z[z],s[z,y].Not())
        if z not in hi:
            for y1 in X0:
                for y2 in B:
                    if y2==y1 or (y2 in X0 and y2<y1): continue
                    c=[s[z,y1].Not(),s[z,y2].Not()]
                    if (y1,y2) in e: c.append(e[y1,y2])
                    M.AddBoolOr(c)
            for y1 in X0:
                for y2 in X2:
                    if y1 not in hi and y2 not in hi: M.AddBoolOr([e[z,y1].Not(),e[z,y2].Not(),e[y1,y2].Not()])
    # value lemmas of the all-r proof (x2 in V, so every normal vertex of B is good)
    vx=[None]*3;u=[0,0,0];nm=[]
    for c in pat: nm.append(classes[c][u[c]]);u[c]+=1
    x2,x3,x4=nm;assert x2 in V
    val=lambda g:sum(e[g,y] for y in B)+sum(s[g,y] for y in B)
    for g in (x3,x4):
        if g in V: M.Add(val(g)<=5)
    for z in V:
        for y in X2:
            if y not in hi: M.AddImplication(Z[z],s[z,y].Not())
        if z not in hi:
            for y1,y2 in itertools.combinations(X2,2):
                if y1 not in hi or y2 not in hi: M.AddBoolOr([s[z,y1].Not(),s[z,y2].Not()])
    HB=[h for h in (x3,x4) if h in B]
    if HB:
        M.Add(val(x2)<=(7 if len(HB)==1 else 8));no=[e[x2,h] for h in HB]
        M.Add(val(x2)<=6+2*sum(no))
    else: M.Add(val(x2)<=6)
    for z in V:
        if z not in hi:
            hs_=[h for h in (x3,x4) if h in B]
            M.Add(val(z)<=3+sum(s[z,h] for h in hs_))
    # symmetry: normal vertices of V ordered by (N_B, solo) weight
    nv=[v for v in V if v not in hi]
    for a,b in zip(nv,nv[1:]): M.Add(sum(e[a,y]*(1+i%5) for i,y in enumerate(B))>=sum(e[b,y]*(1+i%5) for i,y in enumerate(B)))
    norm=[[v for v in C if v not in hi] for C in (X0,X2)]
    seen=set();t0=time.time();it=0
    while True:
        S=cp_model.CpSolver();S.parameters.num_workers=1;S.parameters.max_time_in_seconds=max(1,limit-(time.time()-t0));S.parameters.random_seed=it
        q=S.Solve(M)
        if q==cp_model.INFEASIBLE: return ('INFEASIBLE',it,len(seen),round(time.time()-t0,1))
        if q==cp_model.UNKNOWN: return ('TIMEOUT',it,len(seen))
        adj=[set() for _ in range(n)]
        for (a,b),x in e.items():
            if S.Value(x): adj[a].add(b);adj[b].add(a)
        f=0
        for v in V:
            if not S.Value(Z[v]): continue
            R=equi(frozenset(range(n))-{v},adj,r)
            if R is None: continue
            f=1
            for j in range(30):
                p=list(range(n))
                if j:
                    for N in norm+[nv]:
                        t=N[:];random.shuffle(t)
                        for x,y in zip(N,t): p[x]=y
                P=(p[v],tuple(sorted(tuple(sorted(p[x] for x in C)) for C in R)))
                if P in seen: continue
                seen.add(P);M.AddBoolOr([Z[p[v]].Not()]+[e[x,y] for C in P[1] for x,y in itertools.combinations(C,2) if (x,y) in e])
        if not f: return ('COUNTEREXAMPLE',[v for v in V if S.Value(Z[v])],[(a,b) for a in range(n) for b in adj[a] if a<b])
        it+=1
def job(a): return a,run(*a)
if __name__=="__main__":
    from multiprocessing import Pool
    rs=eval(sys.argv[1]);lim=float(sys.argv[2])
    # classes: 0=X0 (big), 1=V, 2=X2 ; all 27 placements, x3/x4 symmetric
    P=[t for t in itertools.product((1,),range(3),range(3)) if t[1]<=t[2]]
    with Pool(2) as pool:
        for a,R in pool.imap_unordered(job,[(r,p,lim) for r in rs for p in P]): print(a[:2],R,flush=True)
