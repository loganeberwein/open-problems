"""random test of the insertion lemma (P4) for general a: d'(x_j)<=a+2b-j, d'(x_m)<=b, normal<=b-1; high indices I with >=a-1 smaller missing each and, if m in I, >=a missing"""
import random
rng=random.Random(4);cnt=fail=chain=0;import collections
while cnt<200000:
    m=rng.randint(5,9);a=rng.randint(1,m-3);b=m-1-a
    I=[j for j in range(2,m+1) if rng.random()<.75];mis=lambda j:sum(1 for i in range(2,j) if i not in I)
    if any(mis(j)<a-1 for j in I if j<m) or (m in I and (m-1-len(I))<a): continue
    k=rng.randint(1,3);names=[('x',j) for j in I]
    N=len(names)+rng.randint(0,b*k)
    names+=[('n',i) for i in range(N-len(names))];cap={v:(b if v[1]==m else a+2*b-v[1]) if v[0]=='x' else b-1 for v in names}
    if not names: continue
    u=rng.choice(names);cls={v:rng.randrange(b) for v in names if v!=u};adj={v:set() for v in names}
    P=[(p,q) for i,p in enumerate(names) for q in names[i+1:] if u in(p,q) or cls[p]!=cls[q]];rng.shuffle(P);P.sort(key=lambda e:-(e[0][0]=='x')-(e[1][0]=='x')+rng.random()*2)
    for p,q in P:
        if len(adj[p])<cap[p] and len(adj[q])<cap[q]: adj[p].add(q);adj[q].add(p)
    cnt+=1;w=u;st=0
    while 1:
        by=[[q for q in adj[w] if cls.get(q)==c] for c in range(b)];e=[c for c in range(b) if not by[c]]
        if e: cls[w]=e[0];break
        S=[x[0] for x in by if len(x)==1];n=[q for q in S if q[0]=='n'];h=sorted((q for q in S if q[0]=='x'),key=lambda q:-q[1])
        if n: q=n[0]
        elif h and (w[0]=='n' or h[0][1]>w[1]): q=h[0]
        else: fail+=1;break
        c=cls.pop(q);cls[w]=c;w=q;st+=1
        if st>50: fail+=1;break
    chain=max(chain,st)
print('random insertions',cnt,'failures',fail,'longest chain',chain)
