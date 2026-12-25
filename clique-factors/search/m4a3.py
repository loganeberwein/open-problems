# m=4, a=3 (q=1): search for a state where none of the moves of the hand proof applies. UNSAT expected.
import sys,itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def solve(k,kind,pos):  # pos: high->class in {1,2,3(B)} or None; w2:5,w3:4,w4:4
    n=4*k;C=[list(range(k-1)),list(range(k-1,2*k-1)),list(range(2*k-1,3*k-1)),list(range(3*k-1,4*k))]
    H={};used=[0]*4
    for w,p in pos.items():
        if p is None: continue
        H[w]=C[p][used[p]];used[p]+=1
    P=IDPool();E=lambda a,b:P.id(('e',min(a,b),max(a,b)));cl=[]
    cof={v:i for i,X in enumerate(C) for v in X}
    for X in C:
        for a,b in itertools.combinations(X,2): cl.append([-E(a,b)])
    bd={v:3 for v in range(n)};bd[0]=6
    for w,v in H.items(): bd[v]={2:5,3:4,4:4}[w]
    for v in range(n): cl+=CardEnc.atmost([E(v,x) for x in range(n) if x!=v],bd[v],vpool=P,encoding=EncType.seqcounter).clauses
    S,X1,X2,B=C
    def has(z,X):  # reified: z has a neighbour in X
        t=P.id(('h',z,cof[X[0]]));
        if ('d',t) not in done:
            done.add(('d',t));cl.append([-t]+[E(z,x) for x in X]);[cl.append([t,-E(z,x)]) for x in X]
        return t
    done=set()
    for y in B:
        for X in (S,X1,X2): cl.append([E(y,x) for x in X])
    def solo(z,y,X):
        t=P.id(('s',z,y))
        if ('d',t) not in done:
            done.add(('d',t));cl.append([-t,E(z,y)]);[cl.append([-t,-E(x,y)]) for x in X if x!=z];cl.append([t,-E(z,y)]+[E(x,y) for x in X if x!=z])
        return t
    def cnt2(z,X,extra=()):  # list of B-pairs
        return itertools.combinations(X,2)
    def rtrick(z,X):       # z has exactly two B-neighbours, both solo -> success (z itself is no exit witness: it is solo)
        for y1,y3 in itertools.combinations(B,2):
            cl.append([-solo(z,y1,X),-solo(z,y3,X)]+[E(z,y) for y in B if y not in(y1,y3)])
    if kind=='star':
        for X in (X1,X2): cl.append([-has(z,S) for z in X])
        rem=[X1,X2]
        for X,Y in ((X1,X2),(X2,X1)):
            for z in X:
                for y in B: cl.append([-solo(z,y,X),has(z,S)]);cl.append([-solo(z,y,X),has(z,Y)])
                rtrick(z,X)
    else: # chain: X1=U -> S, X2=W -> U only
        U,W=X1,X2
        cl.append([-has(z,S) for z in U]);
        for z in W: cl.append([has(z,S)])
        cl.append([-has(z,U) for z in W]);rem=[W]
        for z in W:
            for y in B: cl.append([-solo(z,y,W),has(z,U)])
            rtrick(z,W)
        for z in U:
            for y in B:
                cl.append([-solo(z,y,U),has(z,S)])
                for v0 in W: cl.append([-solo(z,y,U),has(z,W),has(v0,U),E(v0,y)])
            rtrick(z,U)
    # push: a high vertex in B with a unique neighbour z in a removable class, N_B(z)={w}, z normal
    hv=set(H.values())
    for w in hv&set(B):
        for X in rem:
            for z in X:
                if z not in hv: cl.append([-solo(z,w,X)]+[E(z,y) for y in B if y!=w])
    # moves for w2 in an accessible class
    if 2 in H and pos[2] in (1,2):
        g=H[2];X=C[pos[2]];Y=C[3-pos[2]]
        for t in Y:   # exchange w2 <-> t inside A, t is unique nbr in Y and w2 unique nbr of t in X, both exits survive (t,w2 solo/has nbrs)
            uniq=[E(g,t2) for t2 in Y if t2!=t]+[E(t,x) for x in X if x!=g]
            for y in B:   # y loses its only neighbour
                # exits: t must have a neighbour in S (so it is not the only exit); w2 has a neighbour in S
                cl.append([-E(g,t)]+uniq+[-solo(g,y,X),E(t,y),-has(t,S),-has(g,S)])
        # five-cycle move: w2 has exactly three B-nbrs, all solo: a,b go to X, y goes to Y in place of z_y, z_y and w2 to B
        for y in B:
            for a,b in itertools.combinations([x for x in B if x!=y],2):
                for z in Y:
                    c=[-solo(g,y,X),-solo(g,a,X),-solo(g,b,X)]+[E(g,o) for o in B if o not in(a,b,y)]
                    c+=[-solo(z,y,Y),E(z,g)]+[E(z,o) for o in B if o!=y]+[-has(z,S)]
                    if kind=='chain':
                        # shift of the exit v0 of W into U needs v0 not adjacent to y (true as y is solo for w2 when w2 in W); for w2 in U skip
                        if pos[2]==1: continue
                    cl.append(c)
    with Cadical153(bootstrap_with=cl) as s:
        if s.solve():
            M=set(x for x in s.get_model() if x>0)
            return H,[(a,b) for a,b in itertools.combinations(range(n),2) if E(a,b) in M]
    return None
if __name__=="__main__":
    from multiprocessing import Pool
    J=[]
    for k in (3,4,5,6):
        for kind in ('star','chain'):
            for p2,p3,p4 in itertools.product((None,1,2,3),repeat=3): J.append((k,kind,{2:p2,3:p3,4:p4}))
    with Pool(2) as pool: R=pool.starmap(solve,J)
    bad=[(j,r) for j,r in zip(J,R) if r]
    print(len(J),"cases, surviving states:",len(bad))
    for j,r in bad[:6]: print(j,r)
