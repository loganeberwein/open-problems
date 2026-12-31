"""Genuine extremal counterexamples (made without best.py) must satisfy every clause of Best/Near: base, N0, N1, N3 ordering, static F, gains, and all lazily added F/S clauses."""
import itertools as it,random,sys,time
from collections import Counter
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from near import Near
def parts(vs,sizes):
    if not sizes: yield [];return
    s=sizes[0]
    if len(sizes)>1 and s!=sizes[1]:
        for c in it.combinations(vs,s):
            for p in parts([v for v in vs if v not in c],sizes[1:]): yield [c]+p
    else:
        for c in it.combinations(vs[1:],s-1):
            c=(vs[0],)+c
            for p in parts([v for v in vs if v not in c],sizes[1:]): yield [c]+p
def state(K,adj,Z):
    """accessible set of a proper state, in an order of accessibility"""
    acc=[];ch=True
    while ch:
        ch=False
        for i in range(1,len(K)):
            if i not in acc and (set(K[i])&Z or any(not adj[v]&set(K[j]) for v in K[i] for j in acc)): acc.append(i);ch=True
    return acc
def main(m,r,seed,tl,modes):
    R=random.Random(seed);n=(m-1)*r+1;p=m-1;ALL=[x for x in parts(list(range(n)),[r+1]+[r]*(p-1))];FP=[(z,k) for z in range(n) for k in parts([v for v in range(n) if v!=z],[r]*p)]
    var={};nv=0
    for e in it.combinations(range(n),2): nv+=1;var[e]=nv
    z={v:nv+v+1 for v in range(n)};nv+=n;st=Counter();t0=time.time();pls=Counter()
    base=[[z[v] for v in range(n)]]+[[-z[v]]+[var[e] for c in k for e in it.combinations(c,2)] for v,k in FP]
    while time.time()-t0<tl:
        bd=tuple(sorted((2*m-2-i+R.choice((0,1,2)) if i<m else m-1+R.choice((0,1,2)) for i in range(2,m+1)),reverse=True));hv=R.sample(range(n),m-1);cap={v:m-2 for v in range(n)};cap.update(zip(hv,bd))
        cl=list(base);top=nv
        for v in range(n):
            L=[var[tuple(sorted((v,u)))] for u in range(n) if u!=v]+[-z[v]]
            if cap[v]+1<len(L): c=CardEnc.atmost(L,cap[v]+1,top,encoding=EncType.seqcounter);top=max(top,c.nv);cl+=c.clauses
        K=[range(r+1)]+[range(r+1+i*r,r+1+i*r+r) for i in range(p-1)];cl+=[[-var[e]] for c in K for e in it.combinations(c,2)]
        s=Cadical153(bootstrap_with=cl);ok=s.solve(assumptions=[R.choice((1,-1))*x for x in R.sample(sorted(var.values()),6)]) or s.solve()
        if not ok: st['none']+=1;continue
        M=set(x for x in s.get_model() if x>0);adj=[set() for _ in range(n)]
        for (a,b),x in var.items():
            if x in M: adj[a].add(b);adj[b].add(a)
        Z={v for v in range(n) if z[v] in M};full=lambda v:len(adj[v])+(v not in Z)>=cap[v]+1
        while True:                                       # N0, then N1 with respect to the best state, repeated until stable
            L=[v for v in Z if not full(v)]
            if len(Z)>1 and L: Z.remove(R.choice(L));continue
            best=None
            for k in ALL:
                if any(b in adj[a] for c in k for a,b in it.combinations(c,2)): continue
                ac=state(k,adj,Z);w=(len(ac),sum(cap[v] for i in ac for v in k[i] if v in hv))
                if best is None or w>best[0] or (w==best[0] and R.random()<.3): best=(w,k,ac)
            k=best[1];own={v:i for i,c in enumerate(k) for v in c};P=[(a,b) for a,b in it.combinations(range(n),2) if own[a]!=own[b] and b not in adj[a] and not full(a) and not full(b)]
            if not P: break
            a,b=R.choice(P);adj[a].add(b);adj[b].add(a)
        (a_,_),k,ac=best;kk=[k[0]]+[k[i] for i in ac]+[k[i] for i in range(1,p) if i not in ac];own={v:i for i,c in enumerate(kk) for v in c};hp=tuple(own[v] for v in hv);st['a=%d'%a_]+=1;pls[a_,hp]+=1
        for order in modes:
            N=Near(r,m,a_,hp,bd,order=order)
            pos={v:x for v,x in zip(hv,N.H)}
            for i,c in enumerate(kk):
                key=lambda v:((v in Z) if 1<=i<=a_ else 0,)+tuple(h in adj[v] for h in hv if own[h]!=i)
                nm=sorted([v for v in c if v not in hv],key=key,reverse=False);pos.update(zip(nm,N.norm[i]))
            N.prepare(3);A=[(x if b in adj[a] else -x) for a,b in it.combinations(range(n),2) for x in [N.var.get((pos[a],pos[b]))] if x]+[(N.z[pos[v]] if v in Z else -N.z[pos[v]]) for v in range(n)]
            S=Cadical153(bootstrap_with=N.cl)
            if not S.solve(assumptions=A): st['REJECTED base/static']+=1;print('REJECTED',m,r,bd,hp,kk,Z,adj)
            N.run(3,seed=R.randrange(99),images=8);bad=0;AS=set(A)
            for t in N.lazy:
                c=N.clauseF(t[1],t[2]) if t[0]=='F' else N.clauseS(t[1],t[2]);st['lazy '+t[0]]+=1
                if not any(l in AS for l in c): bad+=1
            if bad: st['REJECTED lazy']+=1;print('LAZY REJECT',bad,m,r,bd,hp)
    print(m,r,dict(st),len(pls),'placements',flush=True)
if __name__=='__main__': main(*map(int,sys.argv[1:4]),float(sys.argv[4]),(True,))
