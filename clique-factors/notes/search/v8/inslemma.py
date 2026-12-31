"""random test of the Insertion Lemma: b classes, graph on their union plus u; high vertices x_j (j=2..m, m=b+2) with d'(x_j)<=2b+1-j for j<m, d'(x_m)<=b, all others (when replaced) <=b-1; not all of x_2..x_m present.
Procedure: put u into a free class; else replace its only neighbour in a class if that is normal; else replace the only high neighbour with the largest index.  Must end, with strictly increasing indices."""
import random
rng=random.Random(7);n=0;depth={};adv=0
for it in range(400000):
    b=rng.randint(3,6);m=b+2;I=list(range(2,m+1));I.remove(rng.choice(I));sz=rng.randint(3,6)
    cl=[[('n',c,i) for i in range(sz)] for c in range(b)];lim=lambda v:(b if v[1]==m else 2*b+1-v[1]) if v[0]=='x' else b-1
    u=rng.choice([('x',j) for j in I]);pos={}
    for j in I:
        if ('x',j)!=u: c=rng.randrange(b) if rng.random()<.4 else min(range(b),key=lambda c:sum(v[0]=='x' for v in cl[c])+rng.random()*.5);cl[c][0]=('x',j)
    V=[v for c in cl for v in c]+[u];adj={v:set() for v in V};col={v:i for i,c in enumerate(cl) for v in c};col[u]=-1
    P=[(p,q) for i,p in enumerate(V) for q in V[:i] if col[p]!=col[q]];rng.shuffle(P)
    P.sort(key=lambda e:-(e[0][0]=='x')-(e[1][0]=='x')+rng.random()*rng.choice((.5,1.5)))     # many high-high edges: adversarial
    for p,q in P:
        if len(adj[p])<lim(p) and len(adj[q])<lim(q): adj[p].add(q);adj[q].add(p)
    cur=u;S=[set(c) for c in cl];d=0;idx=u[1]
    while True:
        N=[S[c]&adj[cur] for c in range(b)];z=[c for c in range(b) if not N[c]]
        if z: S[z[0]].add(cur);break
        o=[c for c in range(b) if len(N[c])==1];no=[c for c in o if next(iter(N[c]))[0]!='x']
        assert cur[0]=='x' and o
        c=no[0] if no else max(o,key=lambda c:next(iter(N[c]))[1]);w=next(iter(N[c]));S[c].remove(w);S[c].add(cur);d+=1
        if w[0]=='x': assert w[1]>idx;idx=w[1]
        cur=w
    assert all(not(adj[v]&s) for s in S for v in s) and sum(map(len,S))==len(V) and sum(len(t)!=sz for t in S)==1
    depth[d]=depth.get(d,0)+1;n+=1
print(n,'insertions; chain lengths',depth)
