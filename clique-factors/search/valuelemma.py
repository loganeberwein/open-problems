# brute-force check of the value lemmas: for every graph on B (|B|=2r+1, normals e<=1, highs e<=2, bipartition r+1/r), every N(g) and solo set,
# if the value of g exceeds the claimed bound then one of the exchange moves applies.
import itertools,sys
def run(r,hs):
    n=2*r+1;X0=list(range(r+1));X2=list(range(r+1,n));fails=0;tests=0
    for side in itertools.product((0,1),repeat=len(hs)):
        H=[];u=[0,0]
        for s in side: H.append((X0 if s==0 else X2)[u[s]]);u[s]+=1
        N0=[v for v in X0 if v not in H];N2=[v for v in X2 if v not in H]
        hp=[(a,b) for a,b in itertools.combinations(H,2) if (a in X0)!=(b in X0)]
        for k in range(len(hp)+1):
          for E in itertools.combinations(hp,k):
            dg={h:sum(h in e for e in E) for h in H}
            for lv in itertools.product(*[range(3-dg[h]) for h in H]):
                p=[N0[:],N2[:]];ed=list(E);ok=True
                for h,l in zip(H,lv):
                    q=p[1] if h in X0 else p[0]
                    if len(q)<l: ok=False;break
                    ed+=[(h,q.pop()) for _ in range(l)]
                if not ok: continue
                for me in range(min(len(p[0]),len(p[1]))+1):
                    G=ed+[(p[0][i],p[1][i]) for i in range(me)];adj=[0]*n
                    for a,b in G: adj[a]|=1<<b;adj[b]|=1<<a
                    full=(1<<n)-1;cols={}
                    for y in range(n):
                        cs=[]
                        R=[v for v in range(n) if v!=y]
                        for C in itertools.combinations(R[1:],r-1):
                            C=(R[0],)+C;c=sum(1<<v for v in C);d=full&~(1<<y)&~c
                            if all(not adj[v]&c for v in C) and all(not adj[v]&d for v in R if d>>v&1): cs.append((c,d))
                        cols[y]=cs
                    for g,size in ((2,4),(3,3),(3,2)):
                        if g==3 and False: continue
                        for N in itertools.combinations(range(n),size):
                            for so in itertools.product((0,1),repeat=size):
                                S=[v for v,s in zip(N,so) if s]
                                if any(not s and v not in H and adj[v] for v,s in zip(N,so)): continue  # non-solo normal is saturated
                                val=size+len(S);hn=[h for h in H if h in N]
                                if g==2: cl=6 if not hn else (7 if len(H)==1 else 8)
                                else: cl=5
                                if val<=cl: continue
                                tests+=1;Nm=sum(1<<v for v in N);win=False
                                for y in S:
                                    oth=[z for z in S if z!=y and not adj[y]>>z&1]
                                    for c,d in cols[y]:
                                        for K in (c,d):
                                            w=K&Nm
                                            if w==0: win|=bool(oth)
                                            elif w&(w-1)==0:
                                                v=w.bit_length()-1
                                                if v in oth: win=True
                                                elif v not in H and [z for z in oth if z!=v]: win=True
                                        if win: break
                                    if win: break
                                fails+=not win
    print('r',r,'highs in B',hs,'tests',tests,'failures',fails,flush=True)
for r in (3,4,5):
    for hs in ((),(3,),(3,4)): run(r,hs)
