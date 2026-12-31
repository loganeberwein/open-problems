"""a=m-2, m-1 high vertices with raised or unlimited bounds: states of genuine counterexamples.  Predictions without any degree bound on high vertices:
 (P1) beta=|high in X_0| is never 2;  (P2) beta=3, V_i without high vertices: M_i={w,e}, all three adjacent to e, and for normal y every normal partner is adjacent to its partner in V_i, and the normal partners of y form a clique"""
import random,time,sys
from collections import Counter
from near import Near
rng=random.Random(int(sys.argv[2]));T=time.time();c=Counter();Near.CARD=False
while time.time()-T<float(sys.argv[1]):
    m=rng.choice((4,5,5,6));a=m-2;r=rng.choice((2,3,4) if m==4 else (2,3,3,4) if m==5 else (2,3));bd=tuple(sorted((None if rng.random()<.5 else 2*m-2-i+rng.randint(0,3) for i in range(2,m+1)),key=lambda q:-(q or 99)))
    beta=rng.choice((2,2,3,3,1,4));hp=[0]*min(beta,m-1)+[rng.randrange(1,a+1) for _ in range(m-1-beta)];rng.shuffle(hp)
    N=Near(r,m,a,tuple(hp),bd,order=True)
    if not N.ok or N.n+m-2>31: continue
    N.prepare(2);R=N.run(8,seed=rng.randrange(99));b=sum(h==0 for h in hp)
    c[m,b,R[0]]+=1
    if R[0]!='COUNTEREXAMPLE': continue
    if b==2: print('P1 VIOLATED',r,m,hp,bd,R[2:])
    H=set(N.H);adj={v:set() for v in range(N.n)}
    for x,y in R[3]: adj[x].add(y);adj[y].add(x)
    Y=[y for y in N.C[0] if y not in H];par={y:{N.col[z]:z for z in adj[y]} for y in Y}
    if b==3:
        for i in range(1,a+1):
            if any(v in H for v in N.C[i]): continue
            M=[v for v in N.C[i] if not any(v in adj[y] for y in Y)]
            if len(M)!=2 or not any(all(h in adj[e] for h in N.C[0] if h in H) for e in M): print('P2a VIOLATED',r,m,hp)
            for y in Y:
                Q=[z for z in par[y].values() if z not in H]
                if any(q not in adj[p] for p in Q for q in Q if p<q): print('P2b VIOLATED',r,m,hp,R[2:])
            c['checked classes']+=1
print(sorted(c.items(),key=str))
