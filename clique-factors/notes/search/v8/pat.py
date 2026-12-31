"""a=m-2, X_0-pattern prescribed: number of normal y in X_0 for every partner type (per accessible class: 0 = normal partner, x = that high vertex).
By 2.1 a normal partner has no other neighbour in X_0, so the labels of all normal partners can be fixed: the i-th normal partner of V_j belongs to the i-th y (in the order of the types) with a normal partner in V_j."""
import itertools
from near import Near
import facts,cntm
Near.CARD=True
def build(m,r,loc,ct,k,w=('21','22'),perm=None):
    """loc: high vertex -> class 0..m-3 or m-2 (=X_0); perm: accessibility position of these classes"""
    c=m-2;perm=perm or tuple(range(1,c+1));hp=tuple(0 if loc[x]==c else perm[loc[x]] for x in sorted(loc));D=cntm.bounds(m)
    N=Near(r,m,c,hp,tuple(D[x]-1 for x in sorted(D)),order=False);
    if not N.ok: return None
    var,z,H=N.var,N.z,set(N.H);name=dict(zip(sorted(loc),N.H));cl=[];X=[y for y in N.C[0] if y not in H];ny={i:[v for v in N.C[i] if v not in H] for i in range(1,c+1)};pt={i:0 for i in ny};blocks=[];j=0
    ts=[t for t in sorted(ct) for _ in range(ct[t])];assert len(ts)==len(X),(len(ts),len(X))
    for y,t in zip(X,ts):
        P={}
        for q in range(c):
            i=perm[q]
            if t[q]: v=name[t[q]]
            else:
                if pt[i]>=len(ny[i]): return None
                v=ny[i][pt[i]];pt[i]+=1;cl.append([-z[v]]);P[q]=v;cl+=[[-var[v,h]] for h in N.C[0] if h in H]
            for u in N.C[i]: cl.append([var[y,u] if u==v else -var[y,u]])
        blocks.append((t,P))
    def new(): return N.new()
    def lex(K1,K2):
        eq=None
        for p,q in zip(K1,K2):
            P=[] if eq is None else [-eq];cl.append(P+[p,-q]);e=new();cl.append(P+[e,p,q]);cl.append(P+[e,-p,-q]);eq=e
    key=lambda v:[var[v,x] for x in N.H if (v,x) in var]
    for (t,P),(t2,P2) in zip(blocks,blocks[1:]):
        if t==t2: lex([l for q in sorted(P) for l in key(P[q])],[l for q in sorted(P2) for l in key(P2[q])])
    hb=[h for h in N.C[0] if h in H]
    for i in ny:
        R=ny[i][pt[i]:]
        for u,v in zip(R,R[1:]): lex([z[u]]+key(u),[z[v]]+key(v))
    N.prepare(k);S={abs(c_[0]):c_[0]>0 for c_ in cl if len(c_)==1}
    allc=N.cl+facts.facts3(N,w)+cl;out=[]                 # simplify by the fixed literals (kept as units too)
    for c_ in allc:
        if len(c_)>1 and any(S.get(abs(l))==(l>0) for l in c_): continue
        out.append(c_)
    N.cl=out;return N
def cases(m,r,loc,D=None): return cntm.solve(m,cntm.bounds(m),loc,enum=r)
