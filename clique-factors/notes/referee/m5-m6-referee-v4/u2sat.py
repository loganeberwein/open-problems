import sys; sys.path.insert(0,'/home/claude/m6')
from gensat import *; import gensat; gensat.LIM=120
for m,r in ((5,2),(5,3),(6,2),(6,3)):
    for beta in (2,3):
        # high vertices: beta in X_0, at most m-1-beta spread over V_2.. ; V_1 has none.  Caps only for normal vertices; high vertices uncapped
        if beta>r: continue
        p=G(m,r);hi=set(p.X0[:beta]);k=m-1-beta
        for i in range(k): hi.add(p.V[1+i%(m-3)][i//(m-3)])
        for v in range(p.n):
            if v in hi: continue
            if v in p.X0: [p.one(v,c) for c in p.V]
            else: p.cap(v,m-2)
        p.run(f"beta={beta}, V_1 without high vertices, high vertices uncapped","UNSAT" if beta==2 else "SAT")
