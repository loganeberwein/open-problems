# m=4 (q=2): for every graph on B with normals e<=1 and `hs` further vertices with e<=2 (bipartition r+1/r):
#  (G) every vertex y of B is good (B-y equitably 2-colourable);
#  (S) if g in V\Z is solo for two non-adjacent vertices, one of the moves M1,M2,M3 applies.  sizes |N(g)|<=4 (g=x2), <=3 (x3,x4)
import itertools,sys
from collections import Counter
def graphs(r,nh,cap=2):
    n=2*r+1;X0=list(range(r+1));X2=list(range(r+1,n))
    for side in itertools.product((0,1),repeat=nh):
        H=[];u=[0,0]
        for s in side: H.append((X0 if s==0 else X2)[u[s]]);u[s]+=1
        if u[0]>len(X0) or u[1]>len(X2): continue
        N0=[v for v in X0 if v not in H];N2=[v for v in X2 if v not in H]
        hp=[(a,b) for a,b in itertools.combinations(H,2) if (a in X0)!=(b in X0)]
        for k in range(len(hp)+1):
          for E in itertools.combinations(hp,k):
            dg={h:sum(h in e for e in E) for h in H}
            if any(dg[h]>cap for h in H): continue
            for lv in itertools.product(*[range(cap+1-dg[h]) for h in H]):
                p=[N0[:],N2[:]];ed=list(E);ok=True
                for h,l in zip(H,lv):
                    q=p[1] if h in X0 else p[0]
                    if len(q)<l: ok=False;break
                    ed+=[(h,q.pop()) for _ in range(l)]
                if ok:
                    for me in range(min(len(p[0]),len(p[1]))+1): yield n,H,ed+[(p[0][i],p[1][i]) for i in range(me)]
def run(r,nh,moves=True):
    badG=0;fail=Counter();tests=0;ng=0
    for n,H,ed in graphs(r,nh):
        ng+=1;adj=[0]*n
        for a,b in ed: adj[a]|=1<<b;adj[b]|=1<<a
        full=(1<<n)-1;cols=[]
        for y in range(n):
            R=[v for v in range(n) if v!=y];cs=[]
            for C in itertools.combinations(R[1:],r-1):
                C=(R[0],)+C;c=sum(1<<v for v in C);d=full&~(1<<y)&~c
                if all(not adj[v]&c for v in C) and all(not adj[v]&d for v in R if d>>v&1): cs.append((c,d))
            cols.append(cs)
        badG+=any(not c for c in cols)
        if not moves: continue
        for size in (2,3,4):
          for N in itertools.combinations(range(n),size):
            for so in itertools.product((0,1),repeat=size):
                S=[v for v,s in zip(N,so) if s]
                if not any(not adj[a]>>b&1 for a,b in itertools.combinations(S,2)): continue
                if any(not s and v not in H and adj[v] for v,s in zip(N,so)): continue
                # a non-solo high has two V-neighbours: e<=1
                if any(not s and v in H and bin(adj[v]).count('1')>1 for v,s in zip(N,so)): continue
                tests+=1;Nm=sum(1<<v for v in N);win=False
                for y in S:
                    oth=[z for z in S if z!=y and not adj[y]>>z&1]
                    if not oth: continue
                    for cd in cols[y]:
                        for K,E in (cd,cd[::-1]):
                            w=K&Nm
                            if w==0: win=True;break
                            if w&(w-1): continue
                            c=w.bit_length()-1
                            if c in S and not adj[c]>>y&1: win=True;break      # c -> V'
                            # c has a neighbour in V' ; other class E
                            e=adj[c]&E
                            if e==0: win=True;break
                            if e&(e-1)==0:
                                c1=e.bit_length()-1
                                # c into E, c1 out: c1 -> V' if free, else c1 into K-c+g
                                nV=((Nm>>c1&1) and (c1 not in S)) or (adj[c1]>>y&1) or not (Nm>>c1&1)
                                if not nV: win=True;break
                                if not (Nm>>c1&1) and adj[c1]&K==1<<c: win=True;break
                        if win: break
                    if win: break
                if not win: fail[(size,len(S),sum(v in H for v in N))]+=1
    print('r',r,'highs in B',nh,'graphs',ng,'graphs with a bad vertex',badG,'tests',tests,'failures',dict(fail),flush=True)
for r in (3,4,5):
    for nh in (0,1,2,3): run(r,nh,moves=nh<3)
