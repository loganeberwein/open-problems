"""controls for a=m-2: states of genuine counterexamples for raised bounds must (1) satisfy the count cntm (Lemma K off), (2) be models of the patterned encoding pat.build (N1 off, it is a property of a maximal H)"""
import sys,random,time,itertools
from collections import Counter
import cntm,pat
from near import Near
from best import placements
B0=cntm.bounds;T=time.time();res=Counter();rng=random.Random(int(sys.argv[2]))
while time.time()-T<float(sys.argv[1]):
    m=rng.choice((5,6,6));r=rng.choice((2,3) if m==5 else (2,2,3));up=rng.choice((1,2,3,4));bd=[max(m,2*m-1-i)-1+rng.randint(0,up) for i in range(2,m+1)];bd.sort(reverse=True)
    c=m-2;hp=tuple(rng.randrange(c+1) for _ in bd);Near.CARD=True;Near.ANYACC=False;N=Near(r,m,c,hp,tuple(bd),order=True)
    if not N.ok: continue
    N.prepare(2);R=N.run(15,seed=rng.randrange(99))
    if R[0]!='COUNTEREXAMPLE': res[m,R[0]]+=1;continue
    H=N.H;adj={v:set() for v in range(N.n)}
    for a,b in R[3]: adj[a].add(b);adj[b].add(a)
    loc={i+2:(c if h==0 else h-1) for i,h in enumerate(hp)};D={i+2:b+1 for i,b in enumerate(bd)};ct=Counter();ok=True
    # accessibility of all classes must really hold (ANYACC is a relaxation)
    acc=set();ch=True
    while ch:
        ch=False
        for i in range(1,c+1):
            if i not in acc and any(v in R[2] or any(not(adj[v]&set(N.C[j])) for j in acc) for v in N.C[i]): acc.add(i);ch=True
    if len(acc)<c: res[m,'not accessible']+=1;continue
    for y in N.C[0]:
        if y in H: continue
        t=[]
        for i in range(1,c+1):
            q=[z for z in adj[y] if N.col[z]==i];assert len(q)==1;t.append(H.index(q[0])+2 if q[0] in H else 0)
        ct[tuple(t)]+=1
    cntm.bounds=lambda m,D=D:D
    v,o=cntm.solve(m,D,loc,fix=ct,R=r,noK=True);a='count ok' if v==r else 'COUNT REJECTS'
    Near.N1=False;Near.ANYACC=True;N2=pat.build(m,r,loc,ct,2);q='nofit' if N2 is None else N2.run(20)[0];Near.N1=True;cntm.bounds=B0
    res[m,a,q]+=1
    if v!=r or q in('nofit','UNSAT'): print('PROBLEM',m,r,bd,hp,ct,v,q,R[2],flush=True)
print(res)
