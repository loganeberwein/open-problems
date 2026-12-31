# every clause of each certificate CNF is a legal clause of the case (re-derived here), and the 42 cases are all placements
import glob,itertools,re
r,p=3,4;n=13;C=[[0,1,2,3],[4,5,6],[7,8,9],[10,11,12]];col={v:i for i,c in enumerate(C) for v in c};tot=0;cases=set()
for f in sorted(glob.glob('cert35/*.cnf')):
    a,h1,h2=map(int,re.search(r'_a(\d)_(\d)(\d)',f).groups());hp=(h1,h2);cases.add((a,hp));used=[0]*4;H=[]
    for c in hp: H.append(C[c][used[c]]);used[c]+=1
    bd=[3]*n;bd[H[0]]=6;bd[H[1]]=5
    var={};nv=0
    for x,y in itertools.combinations(range(n),2):
        if col[x]!=col[y]: nv+=1;var[nv]=frozenset((x,y))
    z={}
    for v in range(n): nv+=1;z[nv]=v
    arcv={};acc=[]
    for c in range(1,a+1):
        L=[k for k,v in z.items() if v in C[c]]
        for d in range(1,c):
            for v in C[c]: nv+=1;arcv[nv]=(v,d);L.append(nv)
        acc.append(frozenset(L))
    B=[v for v in range(n) if col[v]==0 or col[v]>a];zi={v:k for k,v in z.items()}
    for l in open(f).read().split('\n')[1:]:
        if not l: continue
        w=list(map(int,l.split()))[:-1];tot+=1;P=[x for x in w if x>0];N=[-x for x in w if x<0]
        if frozenset(P) in acc and not N: continue
        if len(w)==1 and N and N[0] in z and z[N[0]] in B: continue
        if not N:                                   # y in B has a neighbour in an accessible class
            E=[var[x] for x in P];y=frozenset.intersection(*E);assert len(y)==1;y=min(y);assert y in B;c={col[min(e-{y})] for e in E};assert len(c)==1 and 1<=min(c)<=a and len(E)==3;continue
        if N[0] in arcv or any(x in arcv for x in N):   # arc v->d : v has no neighbour in class d
            assert not P and len(N)==2;q=[x for x in N if x in arcv];e=[x for x in N if x in var];assert len(q)==len(e)==1;v,d=arcv[q[0]];o=var[e[0]]-{v};assert v in var[e[0]] and col[min(o)]==d;continue
        if all(x in var for x in N) and all(x in z for x in P):   # degree
            I=frozenset.intersection(*[var[x] for x in N]);assert len(set(N))==len(N)
            assert any((len(N)==bd[v]+1 and P==[zi[v]]) or (len(N)==bd[v]+2 and not P) for v in I);continue
        assert len(N)==1 and N[0] in z                 # partition of the others into four independent triples
        v=z[N[0]];g={x:set() for x in range(n) if x!=v}
        inside={var[x] for x in P};rest=[x for x in range(n) if x!=v]
        # reconstruct: vertices x,y may be in one part iff same class or listed; need a partition whose cross pairs are exactly `inside`
        def rec(R):
            if not R: return [[]]
            x=R[0];out=[]
            for y,w2 in itertools.combinations(R[1:],2):
                if all(col[i]==col[j] or frozenset((i,j)) in inside for i,j in ((x,y),(x,w2),(y,w2))): out+=[[(x,y,w2)]+q for q in rec([t for t in R if t not in (x,y,w2)])]
            return out
        assert any({frozenset(e) for K in Q for e in itertools.combinations(K,2) if col[e[0]]!=col[e[1]]}<=inside for Q in rec(rest))
want=set()
for a in (1,2,3):
    for hp in itertools.product(range(4),repeat=2):
        q=[c for c in hp if c>a]
        if q and q[0]!=a+1 or len(q)==2 and q[1]>a+2: continue
        want.add((a,hp))
assert cases==want;print(len(cases),'cases, all placements;',tot,'clauses legal')
