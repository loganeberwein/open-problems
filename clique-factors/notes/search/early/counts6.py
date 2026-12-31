"""Independent check of the counting steps of T3-ALL-M-PROOF.md by integer programming (CP-SAT). Every program must be INFEASIBLE.
A class i of r vertices is described by the number of vertices of each type: solo (s=|S_z|, N=|N_B(z)|) or non-solo (N).
Edges between the class and the non-solo y are counted through the pair (or larger set) of neighbours of y in the class."""
import itertools,sys
from ortools.sat.python import cp_model
R=100000
def feas(build):
    M=cp_model.CpModel();build(M);S=cp_model.CpSolver();S.parameters.num_workers=2;S.parameters.max_time_in_seconds=120
    return S.StatusName(S.Solve(M))
V=lambda M,n,a=0,b=10**7:M.NewIntVar(a,b,n)
def classprog(M,b,types,badpair,once=None,R=R):
    """types: dict t->(s,N). y non-solo have exactly two neighbours in the class (pair variables) or >=3 (exc). badpair(t,t') : a y with these two neighbours finishes, so it is forbidden.
    returns r and the counts; imposes |B|=br+1 and that all neighbours are accounted for."""
    r=V(M,'r',2,R);c={t:V(M,str(t),0,R) for t in types};M.Add(sum(c.values())==r)
    T=list(types);p={}
    for i,t in enumerate(T):
        for u in T[i:]:
            p[t,u]=V(M,f'p{t}{u}')
            if badpair(t,u): M.Add(p[t,u]==0)
    # y with k>=3 neighbours: e3[t] = incidences, nt = number of such y
    e3={t:V(M,f'e{t}') for t in T};nt=V(M,'nt');M.Add(sum(e3.values())>=3*nt)
    for t in T:
        s,N=types[t];M.Add(sum((p[k]*(2 if k==(t,t) else 1)) for k in p if t in k)+e3[t]==(N-s)*c[t])
    M.Add(sum(types[t][0]*c[t] for t in T)+sum(p.values())+nt==b*r+1)
    if b==2 and once is not None:
        M.Add(nt==0)                                     # b=2 and D={u}: y has at most two neighbours in u
        for (t,u),q in p.items():
            if once(t,u):                                # at most one y for each pair of vertices (two of them could be exchanged)
                x=V(M,'',0,R*R);M.AddMultiplicationEquality(x,[c[t],c[u]]);M.Add(q<=x) if t!=u else M.Add(2*q<=x-c[t])
    return r,c
if __name__=="__main__":
    ok=True
    def rep(name,st):
        global ok
        ok&=st=='INFEASIBLE';print(f"{name:95s} {st}",flush=True)
    # 1. gap b=t+1, |M0|=3: some y has neighbours {extreme, extreme or N=2b}
    for b in range(2,8):
        ty={('S',s,N):(s,N) for N in range(1,b+1) for s in range(1,N+1)}|{('N',0,N):(0,N) for N in range(0,2*b+2)}
        big=lambda t:t[0]=='N' and t[2]>=2*b
        def g(M): classprog(M,b,ty,lambda t,u:big(t) and big(u) and max(t[2],u[2])==2*b+1)
        rep(f"gap, b={b}: no y with pair (2b+1, >=2b)",feas(g))
        # 2. final double count of the gap
        def h(M):
            r=V(M,'r',2,R);c={t:V(M,str(t)) for t in ty};M.Add(sum(c.values())==r)
            M.Add(sum((ty[t][0]+ty[t][1])*c[t] for t in ty)>=2*(b*r+1))
            z1=[M.NewBoolVar('') for _ in range(2)];M.AddExactlyOne(z1);E,F=('N',0,2*b+1),('N',0,2*b)
            M.Add(c[E]>=2).OnlyEnforceIf(z1[0]);M.Add(c[E]>=1).OnlyEnforceIf(z1[1]);M.Add(c[F]>=1).OnlyEnforceIf(z1[1])
            edges=sum(((2*b-t[2]) if t[0]=='S' else (2*b+1-t[2]))*c[t] for t in ty)-z1[1]
            M.Add(edges>=b*r-(2*b-2))
        rep(f"gap, b={b}: edges from the class to the b classes of T",feas(h))
    # 3. chain W2->W3->u, D={u}, b=2: miss-type = subset of {U,W2,W3} hit;  finish iff one misses U and the other misses W2 or W3
    def chain(b,kmax):
        ty={}
        for hit in itertools.product((0,1),repeat=3):     # (U,W2,W3)
            for N in range(0,b+4):
                if N<=b+3-sum(hit): ty['N',N,hit]=(0,N)
            for s in range(1,2*b+1):
                for N in range(s,b+3):
                    if hit[0] and N<=b+2-hit[1]-hit[2]:
                        cov=not(hit[1] and hit[2])
                        if s<=(b-1 if cov else b): ty['S',s,N,hit]=(s,N)
        H=lambda t:t[-1]
        fin=lambda t,u:any((not H(x)[0]) and not(H(y)[1] and H(y)[2]) for x,y in ((t,u),(u,t)))
        def g(M):
            r,c=classprog(M,b,ty,fin,lambda t,u:False)
            M.Add(sum(c[t] for t in ty if t[0]=='N' and not H(t)[0])>=1)            # the outlet vertex of u
            both=[t for t in ty if t[0]=='S' and H(t)[1:]==(0,0)]
            M.Add(sum(ty[t][0]*c[t] for t in both)<=kmax)                            # they are neighbours of the normal vertex v3
        def g2(M):   # after the last exchange: no two U-missing vertices share two y's
            r=0;r,c=classprog(M,b,ty,fin,lambda t,u:(t[0]=='N' and u[0]=='N' and not H(t)[0] and not H(u)[0] and min(t[1],u[1])<=3),R=2000)
            M.Add(sum(c[t] for t in ty if t[0]=='N' and not H(t)[0])>=1)
            both=[t for t in ty if t[0]=='S' and H(t)[1:]==(0,0)];M.Add(sum(ty[t][0]*c[t] for t in both)<=kmax)
        return g,g2
    g,g2=chain(2,4)
    print("chain, b=2, without the last exchange (control, may be feasible):",feas(g))
    rep("chain, b=2, with the last exchange (r<=2000)",feas(g2))
    # 4. section 4 (alpha=3): class V with x3, both classes meeting Z; and x3 in W of a chain
    bad=0
    for b in range(3,41):
        for r in range(3,60):
            need=2*(b*r+1)
            bad+= 3*b+(b+1)+2*b*(r-2)>=need
            bad+= (2*b+1)+(b+2)+2*b*(r-2)>=need
    rep("section 4: half counts (exact, b<=40, r<60)",'INFEASIBLE' if not bad else f'{bad} violations')
    # 5. section 4, chain, number q of normal vertices of W missing V:  q in {1,2}, or q=3 and b=3
    vals={(b,q) for b in range(3,60) for q in range(2,60) if 2*(b+1)+q*(b-1)<=2*(2*b+1)}
    rep("section 4, chain: q>=2 forces q=2 or (b,q)=(3,3)",'INFEASIBLE' if all(q==2 or (b,q)==(3,3) for b,q in vals) else str(vals))
    # 6. section 5 (alpha=2): types of y by its set of neighbours in V among x2,x3 and the q normal vertices of Z (names forgotten beyond incidence numbers)
    def sec5(b,q,z2,z3):
        def g(M):
            # a[i,j,k]: y adjacent (i) to x2, (j) to x3, to k of the q vertices of Z; none adjacent to a normal vertex outside Z
            a={(i,j,k):V(M,f'a{i}{j}{k}') for i in (0,1) for j in (0,1) for k in range(q+1)}
            for (i,j,k),v in a.items():
                if i+j+k==0 or (i+j+k==1 and (k==1 or (i and z2) or (j and z3))): M.Add(v==0)
            M.Add(sum(a.values())>=b*(q+2)+1)
            M.Add(sum(v for (i,j,k),v in a.items() if i)<=2*b+z2);M.Add(sum(v for (i,j,k),v in a.items() if j)<=2*b-1+z3)
            M.Add(sum(k*v for (i,j,k),v in a.items())<=q*(b+1))
            # {x3,u} together with S_{x3} is a clique with at most b-1 vertices, for each of the q vertices u; {u,u'} likewise
            if q: M.Add(a[0,1,1]+q*a[0,1,0]<=q*(b-1))
            else: M.Add(a[0,1,0]<=b-1)
            if q>=2: M.Add(a[0,0,2]<=(q*(q-1)//2)*(b-1))
        return g
    st=set()
    for b in range(4,13):
        for q in range(0,7):
            for z2 in (0,1):
                for z3 in (0,1):
                    if q or z2 or z3: st.add(feas(sec5(b,q,z2,z3)))
    rep("section 5: all b=4..12, q=0..6, x2/x3 in Z or not",'INFEASIBLE' if st=={'INFEASIBLE'} else str(st))
    # 7. section 6.1 (alpha=2, one high vertex w in V): the remaining equality case only
    left=[]
    for b in range(2,30):
        for q in range(0,12):
            for (Nw,beta,inZ) in ((2*b,0,0),(2*b-1,1,0),(2*b+1,0,1),(2*b,1,1)):
                if not inZ and q==0: continue
                # n = number of y without a normal neighbour outside Z >= b(q+1)+1
                n=b*(q+1)+1
                if inZ: ok_=2*n<=Nw+q*(b+1)+beta
                elif q==1: ok_=n<=Nw+beta
                else: ok_=2*(n-Nw)<=q*(b+1)+beta
                if ok_: left.append((b,q,Nw-2*b,beta,inZ))
    good=all(q==2 and d==0 and be==0 and z==0 for b,q,d,be,z in left)
    rep("section 6.1: only q=2, w=x2, N=2b is left (b<=29)",'INFEASIBLE' if good else str([x for x in left if not(x[1]==2 and x[2]==0 and x[3]==0 and x[4]==0)][:5]))
    print("ALL INFEASIBLE" if ok else "SOMETHING FEASIBLE")
