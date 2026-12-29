"""Runs one case with H[B] fixed exactly: m=5, two accessible classes V=1 (meets Z), W=2 (no Z if chain), B = classes 0 (size r+1) and 3 (size r).
H[B] = high vertices with given edges and leaf numbers, s isolated vertices, the rest K2.  One 2-colouring with classes r+1, r is enough (recolouring B keeps V, W accessible)."""
import sys,itertools,pickle,time
from near import Near
from ta4 import hgraph
from multiprocessing import Pool
BD=(6,5,4,4)
def layout(r,HB,E,leaf,s):
    g=hgraph(HB,E,leaf);col={};comps=[]
    for u in g:
        if u in col: continue
        col[u]=0;st=[u];S=[u]
        while st:
            x=st.pop()
            for y in g[x]:
                if y not in col: col[y]=1-col[x];st.append(y);S.append(y)
        comps.append(S)
    for i in range(s): g['s',i]=set();col['s',i]=0;comps.append([('s',i)])
    q=2*r+1-len(g);assert q%2==0 and q>=0
    for i in range(q//2): g['p',i,0]={('p',i,1)};g['p',i,1]={('p',i,0)};col['p',i,0]=0;col['p',i,1]=1;comps.append([('p',i,0),('p',i,1)])
    for f in itertools.product((0,1),repeat=len(comps)):
        c={u:col[u]^x for S,x in zip(comps,f) for u in S}
        if sum(1 for u in c if c[u]==0)==r+1: return g,c
def build(r,tt,E,leaf,s,k,chain,fact=False,order='A'):
    HB=tuple(x for x,c in zip((2,3,4,5),tt) if c=='B');g,c=layout(r,HB,E,dict(zip(HB,leaf)),s)
    hp=tuple({'V':1,'W':2}.get(t) or (0 if c[x]==0 else 3) for x,t in zip((2,3,4,5),tt))
    N=Near(r,5,2,hp,BD,order=order);N.prepare(k);name={x:v for x,v in zip((2,3,4,5),N.H)};pos={x:name[x] for x in HB}
    for side,cl in ((0,0),(1,3)):
        fr=[v for v in N.C[cl] if v not in N.H];L=[u for u in g if c[u]==side and u not in HB];assert len(fr)==len(L);pos.update(zip(L,fr))
    I=list(g)
    for a,b in itertools.combinations(I,2):
        v=N.var.get((pos[a],pos[b]))
        if v: N.cl.append([v if b in g[a] else -v])
        else: assert b not in g[a]
    if fact:
        import facts,ta9
        N.cl+=facts.facts2(N,pos,g,ta9.status(HB,E,dict(zip(HB,leaf)),s),chain,HB)
    if chain: N.cl+=[[-N.z[v]] for v in N.C[2]]
    return N
def job(t):
    r,tt,E,leaf,s,k,chain,lim=t;T=time.time();N=build(r,tt,E,leaf,s,k,chain);return t,N.run(lim)[:5],round(time.time()-T,1)
if __name__=="__main__":
    J=[(r,)+x[:4]+(int(sys.argv[1]),True,float(sys.argv[2])) for x in pickle.load(open('l6.pkl','rb')) for r in range(6,x[4]+1)]
    with Pool(2) as P:
        for t,R,w in P.imap_unordered(job,J): print(t[:5],R[:1] if R[0]!='COUNTEREXAMPLE' else R,R[1:3],w,flush=True)
