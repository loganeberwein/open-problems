"""Literal check, straight from the note's words: enumerate orderings, embed trees by brute force.
Independent of the subset formulas in graphs.c.  Also checks the per-configuration claims (i),(ii),
step 5 in the proof of (A), and steps 3-4 of (B), over all families / orders / subsets for N<=4."""
import itertools, networkx as nx
from fractions import Fraction as Fr
from networkx.generators.atlas import graph_atlas_g
bad=0; cnt=0
def embeds(T,z,G,S,v):
    To=list(nx.bfs_edges(T,z))
    def rec(i,m):
        if i==len(To): return True
        p,c=To[i]
        return any(rec(i+1,{**m,c:x}) for x in G[m[p]] if x in S and x not in m.values())
    return rec(0,{z:v})
trees=[(T,z) for k in range(1,6) for T in ([nx.empty_graph(1)] if k==1 else nx.nonisomorphic_trees(k)) for z in T]
for G in graph_atlas_g():
    n=len(G)
    if not 1<=n<=5: continue
    perms=list(itertools.permutations(G))
    for T,z in trees:
        cache={}; Q=0
        for s in perms:
            for i,v in enumerate(s):
                key=(v,frozenset(s[:i]))
                if key not in cache: cache[key]=embeds(T,z,G,key[1],v)
                if not cache[key]: Q+=G.degree(v)+1
        cnt+=1; bad+= Fr(Q,len(perms))>(len(T)-1)*n
print("literal Claim W: cases",cnt,"violations",bad)

def ups(N):
    out=[]
    def rec(s,D):
        if s<0: out.append(D); return
        rec(s-1,D)
        if all(s>>x&1 or D>>(s|1<<x)&1 for x in range(N)): rec(s-1,D|1<<s)
    rec((1<<N)-1,0); return out
c1=b1=c2=b2=0
STAR=-1
for N in range(1,5):
    for F in ups(N):
        def stop(seq):       # number of entries of seq revealed when the stop occurs (len(seq)+1 if never)
            Y=0
            if F&1: return 0
            for i,x in enumerate(seq):
                if x!=STAR:
                    Y|=1<<x
                    if F>>Y&1: return i+1
            return len(seq)+1
        for tau in itertools.permutations(range(N)):
            for r in range(N+1):
                for A in itertools.combinations(range(N),r):
                    # slots of A u {*}: * may go to any rank; take tau with * inserted before tau[p]
                    for p in range(N+1):
                        seq=list(tau[:p])+[STAR]+list(tau[p:])
                        sl=[i for i,x in enumerate(seq) if x==STAR or x in A]
                        if sl[0]!=seq.index(STAR): continue      # canonical configuration r=1
                        al=[seq[i] for i in sl[1:]]
                        R=[]
                        for rk in range(1,len(sl)+1):
                            lab=al[:rk-1]+[STAR]+al[rk-1:]
                            q=seq[:]
                            for i,x in zip(sl,lab): q[i]=x
                            t=stop(q); R.append(sum(1 for i in sl if i<t))
                        a=len(A); c1+=1
                        ok=all(R[i]>=R[i+1] for i in range(a))
                        ok&=all(R[i]==R[i+1] or (R[i+1]==i+1 and R[i] in(i+1,i+2)) for i in range(a))
                        rs=sum(R[i]>=i+1 for i in range(a+1))
                        ok&=[R[i]>=i+1 for i in range(a+1)]==[i<rs for i in range(a+1)]
                        ok&=all(x==rs for x in R[rs:]) and (rs==0 or (len(set(R[:rs]))==1 and R[0]<=rs+1))
                        ok&=sum(R)<=(a+2)*rs
                        b1+=not ok
            # (B): v, M; u=STAR
            for v in range(N):
                for r in range(N):
                    for M in itertools.combinations([x for x in range(N) if x!=v],r):
                        seq=[STAR]+list(tau) if True else None
                        for p in range(N+1):
                            seq=list(tau[:p])+[STAR]+list(tau[p:])
                            sl=[i for i,x in enumerate(seq) if x==STAR or x==v or x in M]
                            if sl[0]!=seq.index(STAR): continue
                            rho=[seq[i] for i in sl[1:]]; rp=rho.index(v)+1; m=len(M)
                            rev=[];E=Fr(0);tot=0
                            for l in range(1,m+3):
                                lab=rho[:l-1]+[STAR]+rho[l-1:]
                                q=seq[:]
                                for i,x in zip(sl,lab): q[i]=x
                                rv=q.index(v)<stop(q); rev.append(rv); tot+=rv
                                pos=q.index(v); nb=[x for x in q[:pos] if x==STAR or x in M]
                                if STAR in nb and rv: E+=Fr(1,len(nb))
                            c2+=1
                            ok=len(set(rev[rp:]))==1 and (rev[-1] or not any(rev)) and (m+2)*E<=tot
                            b2+=not ok
print("(A) configurations",c1,"violations",b1," (B) configurations",c2,"violations",b2)
