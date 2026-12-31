import n_accept,near,best,random,itertools as it,time
from collections import Counter
# (i) a=1, m=5: every placement for r=2,3 ; and the last case of U1.5 (only x_2 in V)
c=Counter();T=time.time()
for r in (2,3):
    for a,hp in best.placements(5,4,(2,3)):
        if a!=1: continue
        N=near.Near(r,5,1,hp,(6,5,4,4))
        if not N.ok: c[r,'nofit']+=1;continue
        N.prepare(3);q=N.run(60)[0];c[r,q]+=1
        if hp[0]==1 and 1 not in hp[1:]: c[r,'only x2 in V',q]+=1
print('a=1, m=5:',dict(c),round(time.time()-T))
# (ii) keys S1,S9 (double-lex start): every small graph has a sorted copy?
def sortable(sizes,hs,L,trials,seed):
    R=random.Random(seed);C=[];n=0
    for s in sizes: C.append(list(range(n,n+s)));n+=s
    H=[c[i] for c,h in zip(C,hs) for i in range(h)];nm=[[v for v in c if v not in H] for c in C];own={v:i for i,c in enumerate(C) for v in c};seq=list(range(len(C)));bad=0
    for _ in range(trials):
        A=[[0]*n for _ in range(n)];p=R.choice((.3,.5,.7))
        for u,v in it.combinations(range(n),2):
            if own[u]!=own[v] and R.random()<p: A[u][v]=A[v][u]=1
        z=[R.random()<.4 if own[v] else 0 for v in range(n)];ok=False
        for P in it.product(*[it.permutations(x) for x in nm]):
            f=True
            for i,N in enumerate(P):
                prev=(list(range(i))[:L] if i else [1]);key=lambda v:[z[v]]+[A[v][h] for h in H if own[h]!=i]+[A[v][x] for d in prev for x in P[d]]
                if any(key(a)<key(b) for a,b in zip(N,N[1:])): f=False;break
            if f: ok=True;break
        bad+=not ok
    return bad
for L in (1,9): print('double-lex order S%d: unsortable graphs'%L,sortable((3,2,2,2),(0,0,0,0),L,1500,1),sortable((4,3,3),(1,1,0),L,1500,2),sortable((3,3,3),(0,0,0),L,1500,3))
# (iii) negative control: the author's keys, but the second class reversed -> must fail on unsorted placements of labels
