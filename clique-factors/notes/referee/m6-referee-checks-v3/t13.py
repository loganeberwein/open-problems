from gensat import *; import networkx as nx
from networkx.generators.atlas import graph_atlas_g
for m in (5,6,7):
    n=m-2; ok=bad=0; una=[]
    for g in graph_atlas_g():
        if len(g)!=n: continue
        d=[g.degree(v) for v in g]; allowed=any(sum(x<=k-3 for x in d)>=k for k in range(3,n+1))
        p=G(m,2); P=[c[0] for c in p.V]
        for z in P: p.solo(0,z); p.cap(z,m-2)
        p.cap(0,m-2)
        for a,b in it.combinations(range(n),2): p.cl.append([p.e(P[a],P[b]) if g.has_edge(a,b) else -p.e(P[a],P[b])])
        S=Cadical153(bootstrap_with=p.cl);t=time.time();res='UNSAT'
        while S.solve():
            M=set(x for x in S.get_model() if x>0);A=[set() for _ in range(p.n)]
            for (u,v),x in p.E.items():
                if x in M: A[u].add(v);A[v].add(u)
            f=p.finish(A,[v for v,x in p.Z.items() if x in M])
            if not f: res='SAT';break
            S.add_clause([-p.Z[f[0]]]+[p.E[q] for c in f[1] for q in it.combinations(sorted(c),2) if q in p.E])
            if time.time()-t>40: res='timeout';break
        if allowed: ok+=1; una.append(res)
        else: bad+= res!='UNSAT'
    print(f"1.3 m={m} r=2: allowed graphs {ok} (realised: {una.count('SAT')}), forbidden graphs not refuted: {bad}",flush=True)
