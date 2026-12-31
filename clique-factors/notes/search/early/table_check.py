"""Self-check of the table in section 4 of T3-M5-PROOF.md (m=5, a=2 accessible classes, normal degree <=3, 4 in Z).
Part 1 enumerates vertex types from the DEFINITIONS (degrees, neighbours, solo) and removes only those excluded by a numbered step.
Part 2 compares what is left with what types5.py allows, row by row, in both directions.
Part 3 takes genuine counterexamples with unrestricted high degrees, computes the type of every normal vertex from the graph, and looks it up."""
import itertools,sys,random
from collections import Counter
# ---------- Part 1a: normal vertices y of B.  (e,nW,nO): degree in B, neighbours in W, neighbours in the other class
Bn=[(e,nw,no) for e in range(4) for nw in range(5) for no in range(5) if nw>=1 and no>=1 and e+nw+no<=3]   # y not in Z, a neighbour in both classes
def bname(t):
    e,nw,no=t
    if e==1: return 'e=1: solo in both'
    return {(1,1):'isolated, solo in both',(2,1):'isolated, non-solo in W',(1,2):'isolated, non-solo in the other class'}[nw,no]
print("PART 1a. normal y in B, from d(y)<=3 and a neighbour in each class:")
for t in Bn: print("   e=%d n_W=%d n_other=%d  ->"%t,bname(t))
tableB={'e=1: solo in both':"pr / lf",'isolated, solo in both':"iso[n|x, s]",'isolated, non-solo in W':"iso[N, s]",'isolated, non-solo in the other class':"iso[n|x, N]"}
assert {bname(t) for t in Bn}==set(tableB) and all((nw==1 or nw==2) and (no==1 or no==2) and not(nw==2==no) for e,nw,no in Bn);print("   compared with types5.py: same four types; non-solo always means exactly two neighbours; never non-solo twice. OK")
# ---------- Part 1b: normal vertices z of A.
# a B-neighbour of z is described by (kind, solo): kinds P=has a normal neighbour in B, L=leaf of the high vertex h of B, I=isolated in H[B] and solo in the OTHER class,
# J=isolated and non-solo in the other class, b=bad (isolated), h=the high vertex of B (good; solo there or not in the other class: hs / hn)
def enum(shape,cls,hB):
    """all (inZ, nA, tuple of (kind,solo,mate)) with the degree bound; mates = index pairs that are adjacent"""
    K=['P','I','J']+(['L','b','h'] if hB else []);out=Counter();why=Counter()
    terminal=(shape=='star') or cls=='W'
    for Z in (0,1):
        if shape=='chain' and cls=='W' and Z: continue                # W is disjoint from Z in a chain
        for nA in range(5):
            for nB in range(0,5-nA):
                if nA+nB>3+Z: continue
                for S in itertools.combinations_with_replacement([(k,s) for k in K for s in (1,0)],nB):
                    ks=[k for k,_ in S]
                    if ks.count('h')>1 or ks.count('b')>1: continue
                    if any(k=='J' and not s for k,s in S): continue     # non-solo in both classes: excluded in 1a
                    if any(k in 'PL' and not s for k,s in S): continue  # e=1 is solo in both classes: 1a
                    # adjacency inside N(z): P's may be matched in pairs, L's are adjacent to h, everything else non-adjacent
                    for np in range(ks.count('P')//2+1):
                        P=[i for i,k in enumerate(ks) if k=='P'];adj={(P[2*j],P[2*j+1]) for j in range(np)}
                        if 'h' in ks: adj|={tuple(sorted((i,ks.index('h')))) for i,k in enumerate(ks) if k=='L'}
                        solo=[i for i,(k,s) in enumerate(S) if s];good=[i for i in solo if ks[i]!='b']
                        r=None
                        if 'b' in ks and any(k in 'IJ' or (k=='b' and i!=ks.index('b')) for i,k in enumerate(ks)): why['2.7 (a bad vertex is the only isolated vertex of H[B])']+=1;continue
                        if good and Z: r='2.1 (partner of a good vertex is not in Z)'
                        elif good and nA==0 and terminal: r='2.1 (terminal class: partner has a neighbour in the other class)'
                        elif nA==0 and any(ks[i] in 'PLI' for i in good): r='2.1 (U: y solo in W, so y is not adjacent to an exit)'
                        elif 'h' in ks and S[ks.index('h')][1] and terminal: r='2.4 (high vertex of B with a normal partner in a terminal class)'
                        else:
                            na=[(i,j) for i,j in itertools.combinations(solo,2) if (i,j) not in adj and (i in good or j in good)]
                            if na and nB<=2: r='2.2'
                            elif na and not hB: r='2.2a'
                        if r: why[r]+=1;continue
                        out[(Z,int(nA>0),nB,tuple(sorted(ks[i] for i in solo)),nB-len(solo),bool(len(solo)==2 and tuple(solo) in adj))]+=1
    return out,why
def row(shape,cls,hB,t):
    """the row of types5.py that covers type t, or None. returns (row, slots allowed)"""
    Z,nA,nB,S,ns,adjp=t;chainU=(shape=='chain' and cls=='U')
    if not S:
        cap=4 if Z else 3
        return ('q0/q1, u0/uZ, w0/wE: no partner-vertex',cap) if ns<=cap else None
    if S==('b',): return ('wB / exit with the bad vertex' if not Z else 'uZ with the bad vertex',(2 if cls=='W' else 3))
    if len(S)==1:
        extra=NOEXTRA and 1 if (chainU and S[0] in 'Jh') else 0
        return ('w1 / u1 / g1 / x3alone: partner of one vertex',1+extra)
    if len(S)==2 and adjp and S==('P','P'): return ('wP / uP: partner of an adjacent pair',0)
    if len(S)==2 and adjp and chainU and S==('L','h'): return ('leaf type L: partner of the high vertex and its leaf',0)
    if chainU and hB and set(S)<={'J','h'}: return ('g2 / g3: common partner of vertices non-solo in W',3-len(S))
    return None
print("\nPART 1b/2. normal z in A: types left after the numbered steps, against the rows of types5.py")
NOEXTRA=1
bad=0;used=Counter()
for shape,cls,hB in (('star','W',False),('chain','W',False),('chain','U',False),('chain','W',True),('chain','U',True)):
    T,why=enum(shape,cls,hB);print(f"  {shape}, class {cls}, {'high vertex in B' if hB else 'B normal'}: {len(T)} types left; removed:",dict(why))
    mx={}
    for t in T:
        r=row(shape,cls,hB,t)
        if r is None or t[4]>r[1]: bad+=1;print("     NOT COVERED:",dict(inZ=t[0],nbrA=t[1],N=t[2],solo=t[3],nonsolo=t[4],row=r));continue
        used[r[0]]+=1;mx.setdefault(r,0);mx[r]=max(mx[r],t[4])
    for r,m in sorted(mx.items()): print(f"     {r[0]:62s} slots allowed {r[1]}, largest found {m}")
print("  types not covered by the table:",bad)

NOEXTRA=0;c=0
for shape,cls,hB in (('chain','U',False),('chain','U',True)):
    for t in enum(shape,cls,hB)[0]:
        r_=row(shape,cls,hB,t);c+=(r_ is None or t[4]>r_[1])
NOEXTRA=1
print("  control: with the extra slot for U deleted from the table, the check reports",c,"missing types (must be > 0)");assert c>0
print("\nPART 1c. high vertices of A: largest |N(x)| from the degree bound, against types5.py")
for name,D in (('x2',6),('x3',5)):
    for inZ in (0,1):
        for nA in (0,1): print(f"   {name} {'in Z' if inZ else 'not in Z'}, {'has a' if nA else 'no'} neighbour in the other class: |N| <= {D+inZ-nA}; table: {(D+1) if inZ else (D-1 if nA else D)}");assert ((D+1) if inZ else (D-nA))>=D+inZ-nA
print("   (in Z the table does not use a neighbour in the other class, which only makes it weaker. Who may be partnered with a high vertex is Lemma S, checked by lemmaS.py.)")
# ---------- Part 3: types read off actual graphs
print("\nPART 3. normal vertices of actual states (r,5), a=2, that are counterexamples once the degrees of x2,x3 are not bounded")
src=open('acc5.py').read().replace("bd[H[0]]=2*q0+bump[0];bd[H[1]]=2*q0-1+bump[1]","\n    for hh in H: bd[hh]=n")
src=src.replace('    s=Cadical153','    for v in (C[2] if extra else []): cl.append([-z[v]])\n    s=Cadical153')
E={};exec(src.split("def job")[0],E)
allowed={}
for shape,cls in (('star','W'),('chain','W'),('chain','U')):
    T,_=enum(shape,cls,False);allowed[shape,cls]=set(T)
tot=Counter();miss=0
for r in (2,3,4):
  for seed in range(1,int(sys.argv[1]) if len(sys.argv)>1 else 13):
    for hp,ch in itertools.product(((1,2),(2,1)),(0,1)):
        R=E['run'](r,5,2,hp,limit=60,seed=seed,extra=ch)
        if R[0]!='COUNTEREXAMPLE': tot['no graph: '+R[0]]+=1;continue
        H,Zs,ed=R[1:];n=4*r+1;adj=[set() for _ in range(n)]
        for x,y in ed: adj[x].add(y);adj[y].add(x)
        # relabel at random and let the state stand; classes: 0 = X_0, 1,2 accessible, 3 = rest
        C1=set(range(r+1,2*r+1));C2=set(range(2*r+1,3*r+1));B=set(range(n))-C1-C2;Z=set(Zs)
        z1,z2=bool(C1&Z),bool(C2&Z)
        if z1 and z2: cl=[('star','W',C1,C2),('star','W',C2,C1)]
        else:
            Uc,Wc=(C1,C2) if z1 else (C2,C1);cl=[('chain','W',Wc,Uc),('chain','U',Uc,Wc)]
        tot[cl[0][0]+' states']+=1
        for y in B:
            t=(len(adj[y]&B),len(adj[y]&cl[0][2]),len(adj[y]&cl[0][3]));tot['y checked']+=1
            if t not in Bn: miss+=1;print('   y type missing',t)
        for shape,cls,P,O in cl:
            for v in P-set(H):
                N=adj[v]&B;S=[y for y in N if len(adj[y]&P)==1]
                kind=lambda y:'P' if adj[y]&B else ('J' if len(adj[y]&O)>1 else 'I')
                t=(int(v in Z),int(bool(adj[v]&O)),len(N),tuple(sorted(map(kind,S))),len(N)-len(S),len(S)==2 and S[1] in adj[S[0]])
                tot['z checked']+=1
                if t not in allowed[shape,cls]: miss+=1;print('   z type missing',shape,cls,t)
print("  ",dict(tot),"| types not in the table:",miss)
