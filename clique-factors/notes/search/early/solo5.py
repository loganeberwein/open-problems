# m=5, two accessible classes W,T; B=X0+X2 bipartite (r+1,r), normals e<=1, optional highs in B (caps).
# x in W, not in Z, with a neighbour in T, solo for y1!~y2 : does a move exist?  M1/M2 (+M3 through a high c).
# prints failing abstract types. Non-solo normal vertices of N(x) have e=0.
import itertools,sys
from collections import Counter
def graphs(r,caps):
    n=2*r+1;X=[list(range(r+1)),list(range(r+1,n))]
    for side in itertools.product((0,1),repeat=len(caps)):
        H=[];u=[0,0]
        for s in side: H.append(X[s][u[s]]);u[s]+=1
        P=[[v for v in X[s] if v not in H] for s in (0,1)]
        hp=[(a,b) for (i,a),(j,b) in itertools.combinations(enumerate(H),2) if side[i]!=side[j]]
        for k in range(len(hp)+1):
            for E in itertools.combinations(hp,k):
                dg=[sum(h in e for e in E) for h in H]
                for lv in itertools.product(*[range(c+1-d) for c,d in zip(caps,dg)]):
                    p=[P[0][:],P[1][:]];ed=list(E);ok=True
                    for h,s,l in zip(H,side,lv):
                        if len(p[1-s])<l: ok=False;break
                        ed+=[(h,p[1-s].pop()) for _ in range(l)]
                    if ok:
                        for me in range(min(len(p[0]),len(p[1]))+1): yield n,H,ed+[(p[0][i],p[1][i]) for i in range(me)]
def cols(n,r,adj,y):
    R=[v for v in range(n) if v!=y];out=[];full=sum(1<<v for v in R)
    for C in itertools.combinations(R[1:],r-1):
        c=1<<R[0]
        for v in C: c|=1<<v
        d=full&~c
        if all(not adj[v]&(c if c>>v&1 else d) for v in R): out.append((c,d))
    return out
def analyse(r,caps,sizes):
    fail=Counter();nb=Counter();tests=0
    for n,H,ed in graphs(r,caps):
        adj=[0]*n
        for a,b in ed: adj[a]|=1<<b;adj[b]|=1<<a
        cs=[cols(n,r,adj,y) for y in range(n)]
        I=sum(adj[v]==0 for v in range(n))
        nb[(tuple(bin(adj[h]).count('1') for h in H),I,'bad normals',sum(not cs[v] for v in range(n) if v not in H),'bad highs',tuple(int(not cs[h]) for h in H))]+=1
        # vertices up to twins: canonical signature
        sig=[(v in H and H.index(v),tuple(sorted((w in H and H.index(w)) for w in range(n) if adj[v]>>w&1))) for v in range(n)]
        seen=set()
        for size in sizes:
            for N in itertools.combinations(range(n),size):
                for so in itertools.product((0,1),repeat=size):
                    S=[v for v,s in zip(N,so) if s]
                    if any(not s and v not in H and adj[v] for v,s in zip(N,so)): continue
                    if not any(not adj[a]>>b&1 for a,b in itertools.combinations(S,2)): continue
                    pr=sum(1 for a,b in itertools.combinations(N,2) if adj[a]>>b&1)
                    key=tuple(sorted((str(sig[v]),s,sum(adj[v]>>w&1 for w in N)) for v,s in zip(N,so)))+(pr,)
                    if key in seen: continue
                    seen.add(key);tests+=1;Nm=sum(1<<v for v in N);win=False
                    for y in S:
                        oth=[z for z in S if z!=y and not adj[y]>>z&1]
                        if not oth: continue
                        for cd in cs[y]:
                            for K,E in (cd,cd[::-1]):
                                w=K&Nm
                                if w==0: win=True;break
                                if w&(w-1): continue
                                c=w.bit_length()-1
                                if c in S and not adj[c]>>y&1: win=True;break
                                if c in H: continue
                                if adj[c]&E==0: win=True;break
                            if win: break
                        if win: break
                    if not win:
                        fail[(size,'solo',len(S),'pairs in N',pr,'isolated in N',sum(adj[v]==0 for v in N),'I',I,'highs in N',sum(v in H for v in N),'hs solo',sum(h in S for h in H),'e',tuple(bin(adj[h]).count('1') for h in H))]+=1
    return tests,fail,nb
if __name__=="__main__":
    for r in (4,5):
        for caps,sz in (((),(2,3,4,5)),((3,),(2,3,4,5)),((4,),(2,3,4))):
            t,f,nb=analyse(r,caps,sz)
            print('r',r,'caps',caps,'tests',t,'failing types',len(f),flush=True)
            for k in sorted(f): print('   ',k)
            print('    bad:',[k for k in nb if k[3] or any(k[5])])
