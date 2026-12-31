"""clauses from section 2 (a=m-2, X_0=B independent) for the current state: facts 2.1, 2.2, 2.3(a), 2.4"""
import itertools
def facts3(N,which=('21','22')):
    var,z,C,H,A=N.var,N.z,N.C,set(N.H),sorted(N.A);cl=[];X=[y for y in C[0] if y not in H];V={i:C[i] for i in A}
    for y in X:
        for i in A:
            for u,v in itertools.combinations(V[i],2): cl.append([-var[y,u],-var[y,v]])         # y normal: exactly one partner per class (degree count)
            for v in V[i]:
                cl.append([-var[y,v],-z[v]])                                                       # partner not in Z
                for j in A:
                    if j!=i: cl.append([-var[y,v]]+[var[v,u] for u in V[j]])                       # partner hits every other class
                if v not in H:
                    for y2 in C[0]:
                        if y2!=y: cl.append([-var[y,v],-var[y2,v]])                                # normal partner: N_B={y}
                    for j in A:
                        if j!=i: cl+=[[-var[y,v],-var[v,u],-var[v,w]] for u,w in itertools.combinations(V[j],2)]
    if '22' in which:
        for y in X:
            for i in A:
                for v in V[i]:
                    if v in H: continue
                    for j in A:
                        if j==i: continue
                        for u in V[j]:
                            if u in H: continue
                            p=[-var[y,v],-var[v,u]]
                            cl+=[p+[var[y,u],-var[u,y2]] for y2 in C[0] if y2!=y]                  # no neighbour in X_0
                            cl.append(p+[-z[u]])
                            cl.append(p+[var[y,u]]+[var[u,w] for w in V[i] if w!=v])               # second neighbour in V_i
                            for k in A:
                                if k not in (i,j): cl.append(p+[var[u,w] for w in V[k]])
    if '23' in which:
        for y in X:
            for t in itertools.product(*[[v for v in V[i] if v not in H] for i in A]):
                for a,b in itertools.combinations(t,2): cl.append([-var[y,v] for v in t]+[-var[a,b]])
    return cl
def facts2(N,pos,g,bad,chain,HB):
    """a=2, H[B] prescribed; pos: vertex of the structure -> vertex of H; g: H[B]; good vertices are known.  Clauses (R2),(R3),(R5) for good vertices."""
    var,z,C,H=N.var,N.z,N.C,set(N.H);cl=[];V,W=C[1],C[2]
    def isbad(u): return bad.get('K1') if u[0]=='s' else bad.get(('l',u[1])) if u[0]=='l' else False
    def good(u): return not bad[u] if u in HB else not isbad(u)
    U=list(g)
    def solo(y,v,X): return [-var[y,v]]+[var[y,u] for u in X if u!=v]          # negation of: y solo at v in X
    for u in U:
        y=pos[u]
        if not good(u): continue
        for X,O in ((V,W),(W,V)):
            for v in X:
                s=solo(y,v,X);cl.append(s+[-z[v]]);hit=[var[v,o] for o in O]
                free=chain and X is V                                               # upper class of a chain: needs y solo in W
                if free: cl+=[s+solo(y,w,W)+hit for w in W]
                else: cl.append(s+hit)
                if v in H: continue
                if u in HB:                                                         # (R3)
                    if free: cl+=[s+solo(y,w,W) for w in W]
                    else: cl.append(s)
                for u2 in U:                                                        # (R5)
                    if u2==u or u2 in g[u]: continue
                    if not free and good(u2) and U.index(u2)<U.index(u): continue
                    t=s+solo(pos[u2],v,X)
                    if free: cl+=[t+solo(y,w,W) for w in W]
                    else: cl.append(t)
    return [sorted(set(c)) for c in cl if not any(-l in c for l in c)]
def facts1(N):
    """a=1 (section 1): every y in B is good. 0.2: not solo at Z. 1.1: high not solo at normal/lighter (order x2>x3>x4>x5). 1.3: S_z of a normal z is a clique"""
    var,z,C,H=N.var,N.z,N.C,N.H;V=C[1];cl=[];B=sorted(N.B)
    def solo(y,v): return [-var[y,v]]+[var[y,u] for u in V if u!=v]
    for y in B:
        for v in V:
            s=solo(y,v);cl.append(s+[-z[v]])
            if y in H and (v not in H or H.index(v)>H.index(y)): cl.append(s)
            if v not in H:
                for y2 in B:
                    if y2>y: cl.append(s+solo(y2,v)+([var[y,y2]] if (y,y2) in var else []))
    return cl
