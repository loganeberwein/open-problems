import itertools
def finish(n,E,Z,r,p):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b);adj[b].add(a)
    def eq(V):
        if not V: return True
        v=min(V);R=[u for u in V if u>v and u not in adj[v]]
        for T in itertools.combinations(R,r-1):
            if all(b not in adj[a] for a,b in itertools.combinations(T,2)) and eq(V-{v}-set(T)): return True
        return False
    return [z for z in Z if eq(set(range(n))-{z})]
C=[{0,1,2},{3,4},{5,6},{7,8}];K=[(a,b) for A,B in itertools.combinations(C,2) for a in A for b in B]
G1=[e for e in K if e not in {(0,6),(5,7),(5,8),(6,8)}];print('outlet example: finishing z:',finish(9,G1,{6},2,4),' 0 solo at 5:',(0,5) in G1 and (0,6) not in G1,' 5 misses {7,8}:',(5,7) not in G1 and (5,8) not in G1)
G2=[e for e in K if e not in {(0,6),(5,7),(5,8),(6,8),(2,5),(3,6),(4,6)}];print('(R4) example: finishing z:',finish(9,G2,{5,7,8},2,4))
# Lemma K, 4 colours: leaving counts (l1..l4), adversarial blocked colours
def lk(l):
    for B in itertools.product(*[list(itertools.combinations(range(4),x)) for x in l]):
        if not any(all(p[i] not in B[i] for i in range(4)) for p in itertools.permutations(range(4))): return False
    return True
print('Lemma K fails for sums<=5:',[l for l in itertools.combinations_with_replacement(range(5),4) if sum(l)<=5 and not lk(l)])
# arithmetic of Theorem U1: maximum of sum of ex over V
def mx(m):
    b=m-2;worst={}
    H=range(2,m+1)
    for J in itertools.chain.from_iterable(itertools.combinations(H,k) for k in range(1,m)):
        t=J[0];I=[k for k in H if k not in J]
        for ZJ in itertools.chain.from_iterable(itertools.combinations(J,k) for k in range(len(J)+1)):
            tot=0
            own={j:0 for j in J if j not in ZJ and j>t}
            for k in I:                                   # each high k>t of B solo at the one x_j, j>k, j not in Z (maximal: any one)
                c=[j for j in own if j>k and k>t]
                if c: own[c[-1]]+=1
            for j in J:
                N=(2*b+2-j if j<m else b+1)+(j in ZJ);S=0 if j in ZJ else (b-1 if j==t else own[j]);tot+=N+S-(2*b-1)
            for zn in (0,1):                              # a normal vertex in V and Z
                if not zn and (not ZJ or max(ZJ)<m-1): continue          # F1/F2 finish
                if len(J)==1: continue                                     # treated separately
                s=tot+(2-b if zn else 0);r=s-2;need=max(2,len(J)+zn)
                if r>=need: worst[J,ZJ,zn]=r
    return worst
for m in range(5,13): print(m,'violations of r+2 > sum ex:',mx(m))
