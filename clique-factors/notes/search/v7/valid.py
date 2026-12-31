"""validation of the method: (3,5) all 42 placements must be UNSAT (as in v4, where every case has a certificate checked by an independent program);
with unlimited degrees the verdicts must agree with the old program unres.py; counterexamples are re-checked from the definition."""
from cube import *
def check(r,m,a,hp,bd,R):
    Zs,ed=R[2],R[3];n=(m-1)*r+1;adj=[0]*n
    for x,y in ed: adj[x]|=1<<y;adj[y]|=1<<x
    c=Case(r,m,a,hp,bd);assert all(c.col[x]!=c.col[y] for x,y in ed)
    for v in range(n):
        b=bd[c.H.index(v)] if v in c.H else m-2
        assert b is None or bin(adj[v]).count('1')<=b+(v in Zs)
    from rooted import equi
    A=[set(i for i in range(n) if adj[v]>>i&1) for v in range(n)]
    assert Zs and all(equi(frozenset(range(n))-{v},A,r) is None for v in Zs);return True
if __name__=="__main__":
    sys.path.insert(0,'..')
    with Pool(2) as P:
        out=[]
        for a in (3,2,1):
            for hp in places(5,a,2): out.append(solve(P,3,5,a,hp,(6,5))[0])
        print('(3,5), bounds (6,5):',{x:out.count(x) for x in set(out)},flush=True)
        for r,m in ((2,4),(3,4),(2,5),(3,5)):
            ce=[]
            for a in range(m-2,0,-1):
                for hp in places(m,a,2):
                    if hp[0]>hp[1]: continue
                    v=solve(P,r,m,a,hp,(None,None))
                    if v[0]=='COUNTEREXAMPLE': check(r,m,a,hp,(None,None),v[1]);ce.append((a,hp))
            print((r,m),'unlimited degrees: counterexamples (re-checked) exactly for (a,placement) =',ce,flush=True)
