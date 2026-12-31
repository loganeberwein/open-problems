"""counter encoding of the degree bounds agrees with the explicit one: same answer on random cases (raised and true bounds), models have legal degrees"""
import random
from near import Near
from best import placements
rng=random.Random(4);from collections import Counter;c=Counter()
P=list(placements(5,4,()))
for i in range(160):
    a,hp=rng.choice(P);bd=rng.choice([(6,5,4,4),(7,6,5,5),(8,7,6,6),(7,7,6,6)]);r=rng.choice((2,3));R=[]
    for card in (False,True):
        Near.CARD=card;N=Near(r,5,a,hp,bd,order=rng.choice((True,'S9')))
        if not N.ok: break
        N.prepare(2);q=N.run(60);R.append(q[0])
        if q[0]=='COUNTEREXAMPLE':
            deg=[0]*N.n
            for x,y in q[3]: deg[x]+=1;deg[y]+=1
            assert all(deg[v]<=N.deg[v]+(v in q[2]) for v in range(N.n))
    if len(R)==2: c[tuple(R)]+=1
print(c)
