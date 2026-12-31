"""soundness of b1cnt (a=3): genuine counterexample states under raised bounds must satisfy the count (Lemma K parts switched off)"""
import itertools,sys,time,random
from near import Near
from best import placements
from collections import Counter
s=open('b1cnt.py').read().split('if __name__')[0]
s=s.replace("if not hp or (len(hp)==1 and D[hp[0]]<=5): M.Add(w==0)","M.Add(w<=v)").replace("M.Add(sum(L)<=c[t])","pass").replace("def solve(D,loc,cap=60,detail=False,extra=True):","def solve(D,loc,cap=60,detail=False,extra=True,fix=None,R=None):").replace("    M.Maximize(r);","    if fix is not None:\n        M.Add(r==R)\n        for t,v in c.items(): M.Add(v==fix.get(t,0))\n    M.Maximize(r);")
G={};exec(compile(s,'b1','exec'),G);res=Counter();T=time.time();J=[(r,bd,hp,sd) for r in (2,3) for bd in ((9,8,7,7),(8,7,6,6),(10,9,8,8),(7,6,5,5),(9,9,9),(7,7,7,7)) for a,hp in placements(5,len(bd),()) if a==3 for sd in (0,1)]
random.Random(2).shuffle(J)
for r,bd,hp,sd in J:
    if time.time()-T>float(sys.argv[1]): break
    N=Near(r,5,3,hp,bd)
    if not N.ok: continue
    N.prepare(3);R=N.run(20,seed=sd)
    if R[0]!='COUNTEREXAMPLE': res[R[0]]+=1;continue
    H=N.H;adj={v:set() for v in range(N.n)}
    for a,b in R[3]: adj[a].add(b);adj[b].add(a)
    c=Counter()
    for y in N.C[0]:
        if y in H: continue
        t=[]
        for i in (1,2,3):
            q=[z for z in adj[y] if N.col[z]==i];assert len(q)==1;t.append(H.index(q[0])+2 if q[0] in H else 0)
        c[tuple(t)]+=1
    loc={i+2:{0:3}.get(h,h-1) for i,h in enumerate(hp)};D={i+2:b+1 for i,b in enumerate(bd)}
    v=G['solve'](D,loc,fix=c,R=r);res['OK' if v==r else 'REJECTED']+=1
    if v!=r: print(r,bd,hp,c,R[2],R[3])
print(res)
