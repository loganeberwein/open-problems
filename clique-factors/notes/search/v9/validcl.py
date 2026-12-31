"""Independent check of the certificate clauses of a case, from the definition only (does not use near.py's clause construction):
 F: (v, partition): partition = 4 classes of size r covering V-v; clause = {not z_v} + all pairs inside a class that lie in different classes of the state.
 S: better state: 4 classes, sizes r+1,r,r,r covering V; accessibility order certified; more accessible classes, or as many and more weight, big class not certified accessible.
 G (one accessible class): V-z+y, z into class d, y2: re-derived. """
import itertools,re
def pairs(K,col): return {frozenset(e) for k in K for e in itertools.combinations(k,2) if col[e[0]]!=col[e[1]]}
def check(N):
    r,n,col=N.r,N.n,N.col;edge={v:frozenset(e) for v,e in N.inv.items()};zi={v:i for i,v in enumerate(N.z)};cnt={'F':0,'S':0,'G':0}
    def F(c,v,K):
        assert len(K)==4 and all(len(k)==r for k in K) and sorted(x for k in K for x in k)==[x for x in range(n) if x!=v]
        neg=[-l for l in c if l<0];assert len(neg)==1 and zi[neg[0]]==v and {edge[l] for l in c if l>0}==pairs(K,col);cnt['F']+=1
    for c,(t,v,K) in N.static: F(c,v,K)
    for x in N.lazy:
        if x[0]=='F': F(N.clauseF(x[1],x[2]),x[1],x[2]);continue
        K,cert=x[1:];assert sorted(map(len,K))==[r]*3+[r+1] and sorted(v for k in K for v in k)==list(range(n));acc=[];req=pairs(K,col);Z=set()
        for t in cert:
            if t[1]=='z': assert t[2] in K[t[0]];Z.add(t[2])
            else: assert t[1] in K[t[0]] and t[2] in acc;req|={frozenset((t[1],q)) for q in K[t[2]] if col[q]!=col[t[1]]}
            assert t[0] not in acc;acc.append(t[0])
        assert all(len(K[i])==r for i in acc);w=sum(q for h,q in zip(N.H,N.wt) if any(h in K[i] for i in acc));assert len(acc)>N.a or (len(acc)==N.a and w>N.W)
        c=N.clauseS(K,cert);assert {edge[l] for l in c if l>0}==req and {zi[-l] for l in c if l<0}==Z;cnt['S']+=1
    for c in N.gains():
        P=[l for l in c if l>0];assert len(P)==len(c);zz=[zi[l] for l in P if l in zi];assert len(zz)==1;z=zz[0];E={edge[l] for l in P if l in edge};assert col[z]==1;good=False;V=[v for v in range(n) if col[v]==1]
        for y in range(n):
            if col[y]==1 or not all(frozenset((y,w)) in E for w in V if w!=z): continue
            for d in (0,2,3):
                Q=[[v for v in range(n) if col[v]==i and v not in (y,z)]+([y] if i==1 else [])+([z] if i==d else []) for i in range(4)]
                if sorted(map(len,Q))!=[r]*3+[r+1] or not pairs(Q,col)<=E: continue
                for y2 in range(n):
                    if col[y2]!=1 and y2!=y and {frozenset((y2,q)) for q in Q[1] if col[q]!=col[y2]}<=E: good=True
        assert good,c;cnt['G']+=1
    return cnt
if __name__=="__main__":
    import sys,certall,cert,random;from multiprocessing import Pool
    def j(sp):
        N=cert.make(sp)
        if N is None: return None
        if sp[0]=='P' and sp[1]<=4: assert N.run(3000)[0]=='UNSAT'
        return check(N)
    tot={}
    for fam in sys.argv[2:]:
        S=certall.specs(fam);k=int(sys.argv[1]);S=S if k==0 else random.Random(3).sample(S,min(k,len(S)))
        with Pool(2) as P:
            m=0
            for c in P.imap_unordered(j,S):
                if c:
                    m+=1
                    for a in c: tot[a]=tot.get(a,0)+c[a]
        print(fam,m,'cases; running totals of legal clauses',tot,flush=True)
