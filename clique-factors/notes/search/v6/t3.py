from cube import *
r,m,a,hp,bd=3,6,1,(1,1),(8,7);c=Case(r,m,a,hp,bd);c.bd=bd
Q=split(c,(),[],0)
import sys
for want in ([2,2,1,1],[3,3,3,0]):
    lab,L=[q for q in Q if [sum(x) for x in q[0][0]]==want][0]
    S=split(c,lab,L,1);random.Random(1).shuffle(S);base=c.cl;pool=[];ts=[]
    for lb,A in S[:40]:
        c.cl=base+pool;t=time.time();R=c.run(20,images=60,assume=A);pool+=c.lazy[::3];ts.append((round(time.time()-t,1),R[0][:3],R[1],[sum(x) for x in lb[1]]))
        if len(pool)>30000: pool=random.sample(pool,15000)
    print(want,len(S),sorted(ts,reverse=True)[:12],sum(x[0] for x in ts),flush=True)
