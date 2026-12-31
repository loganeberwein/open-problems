"""fixed-H[B] encoding is not vacuous: with raised bounds it is satisfiable for the structures of genuine counterexamples, and every such model is checked from the definition"""
import sound,fixb,itertools,random,sys,time
from near import Near
from best import placements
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
bd=(7,6,5,5);fixb.BD=bd;r=3;ok=0;gen=0;T=time.time();P=[(a,hp) for a,hp in placements(5,4,()) if a==2 and any(c in (0,3) for c in hp)];random.Random(5).shuffle(P);seen=set()
for a,hp in P:
    if time.time()-T>150: break
    N=Near(r,5,2,hp,bd)
    if not N.ok: continue
    N.prepare(3);R=N.run(20)
    if R[0]!='COUNTEREXAMPLE': continue
    assert genuine(r,R[2],R[3],bd,N.H);gen+=1
    conf,loc,E,leaf,s=sound.analyse(r,hp,bd,R[2],R[3])
    if conf!='WV': continue
    Near.N1=False;M=fixb.build(r,''.join(loc.values()),E,tuple(leaf.values()),s,3,True);Q=M.run(60);Near.N1=True
    assert Q[0]=='COUNTEREXAMPLE',(hp,loc,E,leaf,s,Q);assert genuine(r,Q[2],Q[3],bd,M.H);ok+=1;seen.add((''.join(loc.values()),E,tuple(leaf.values()),s))
print('genuine counterexamples',gen,'; fixed-B encodings satisfiable and models genuine:',ok,'distinct structures',len(seen))
