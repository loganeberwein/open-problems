import sound,fixb,itertools,random,facts,ta9
from near import Near
import ctl_genuine as cg
random.seed(1);bd=(7,6,6,5);hp=(1,0,1,2);r=3;fixb.BD=bd
def states(n,adj,r,Zs,wt,H):
    """all states: colourings with classes r+1,r,r,r; yields (a,weight)"""
    best=None;ind=lambda S:all(not(adj[v]&S) for v in S)
    V=set(range(n));I=[frozenset(c) for c in itertools.combinations(range(n),r) if ind(set(c))];cnt=0;out={}
    for big in itertools.combinations(range(n),r+1):
        if not ind(set(big)): continue
        R=V-set(big);v0=min(R)
        for A in I:
            if v0 not in A or not A<=R: continue
            R2=R-A;v1=min(R2)
            for B in I:
                if v1 not in B or not B<=R2: continue
                C=frozenset(R2-B)
                if not ind(C): continue
                K=[A,B,C];acc=set();ch=True
                while ch:
                    ch=False
                    for i,k in enumerate(K):
                        if i not in acc and (k&Zs or any(not(adj[v]&K[j]) for j in acc for v in k)): acc.add(i);ch=True
                w=sum(q for h,q in zip(H,wt) if any(h in K[i] for i in acc));key=(len(acc),w);out[key]=out.get(key,0)+1
    return out
hit=0
for sd in range(4000):
    Near.N1=True;Near.CARD=True;N=Near(r,5,2,hp,bd);N.prepare(3);v=sorted(N.var);R=N.run(20,seed=sd,assume=[random.choice((1,-1))*N.var[k] for k in random.sample(v,4)])
    if R[0]!='COUNTEREXAMPLE': continue
    conf,loc,E,leaf,s=sound.analyse(r,hp,bd,R[2],R[3])
    if conf!='WV' or leaf!={3:3}: continue
    Near.N1=False;res={}
    for f in (False,True): M=fixb.build(r,''.join(loc.values()),E,(3,),s,3,True,f,order='B');res[f]=M.run(60)[0]
    adj={v:set() for v in range(N.n)}
    for a,b in R[3]: adj[a].add(b);adj[b].add(a)
    S=states(N.n,adj,r,set(R[2]),(8,4,2,1),N.H);mine=(2,8+2+1)
    print(sd,s,res,'state of the sample',mine,'best states of this graph',sorted(S.items(),reverse=True)[:3],flush=True);hit+=1
    if hit>=6: break
