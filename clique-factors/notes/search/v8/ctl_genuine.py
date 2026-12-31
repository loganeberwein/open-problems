def genuine(r,Zs,E,bd,H):
    import networkx as nx
    n=4*r+1;adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b);adj[b].add(a)
    D=[3]*n
    for x,b in zip(H,bd): D[x]=b
    assert all(len(adj[v])<=D[v]+(v in Zs) for v in range(n)) and Zs
    from pysat.solvers import Cadical153
    for z in Zs:                                    # no equitable 4-colouring of H-z: complete search, independent encoding
        V=[v for v in range(n) if v!=z];x={(v,c):i+1 for i,(v,c) in enumerate(itertools.product(V,range(4)))};s=Cadical153()
        for v in V: s.add_clause([x[v,c] for c in range(4)])
        for a,b in E:
            if z not in (a,b):
                for c in range(4): s.add_clause([-x[a,c],-x[b,c]])
        for c in range(4):
            for T in itertools.combinations(V,r+1): s.add_clause([-x[v,c] for v in T])
        if s.solve(): return False
    return True
