# Independent check that every CNF clause is one of the four legal types (does not use the generator). usage: validate.py DIR
import json,glob,sys,itertools
tot=0;cases={}
for f in sorted(glob.glob(sys.argv[1]+'/*.json')):
    J=json.load(open(f));r,m,pat=J['r'],J['m'],J['pattern_x2_x3_x4'];p=m-1;n=p*r+1
    C=[list(range(0,r+1))]+[list(range(r+1+i*r,r+1+(i+1)*r)) for i in range(p-1)];assert J['classes']==C
    used=[0]*p;bd=[m-1]*n
    for i,c in enumerate(pat): bd[C[c][used[c]]]=max(m,2*m-1-(i+2));used[c]+=1
    assert bd==J['bound'];col={v:i for i,X in enumerate(C) for v in X}
    var=[None]+J['vars'];E={};Z={}
    for i,x in enumerate(var):
        if x is None: continue
        if x[0]=='e': assert col[x[1]]!=col[x[2]];E[i]=frozenset(x[1:])
        else: Z[i]=x[1]
    assert len(set(E.values()))==len(E)==sum(col[a]!=col[b] for a,b in itertools.combinations(range(n),2)) and sorted(Z.values())==list(range(n))
    L=open(f[:-5]+'.cnf').read().split('\n');h=L[0].split();assert int(h[2])==len(var)-1 and int(h[3])==len(J['clauses'])
    cl=[list(map(int,l.split()))[:-1] for l in L[1:] if l];assert len(cl)==len(J['clauses'])
    for c in cl:
        ne=[E[-l] for l in c if -l in E];pe=[E[l] for l in c if l in E];nz=[Z[-l] for l in c if -l in Z];pz=[Z[l] for l in c if l in Z]
        assert len(ne)+len(pe)+len(nz)+len(pz)==len(c)
        if ne:                                   # degree clause: a star at v with bound(v) leaves + z_v, or bound(v)+1 leaves
            assert not pe and not nz and len(set(ne))==len(ne);I=frozenset.intersection(*ne) if len(ne)>1 else ne[0]
            assert any((pz==[v] and len(ne)==bd[v]) or (pz==[] and len(ne)==bd[v]+1) for v in I)
        elif nz: ok_p=True
        else: assert not pe and sorted(pz)==C[1]  # Z meets X1
    for t,c in zip(J['clauses'],cl):
        if t[0]=='p':
            v,P=t[1];assert sorted(x for K in P for x in K)==[x for x in range(n) if x!=v] and all(len(K)==r for K in P) and len(P)==p
            want={frozenset(e) for K in P for e in itertools.combinations(K,2) if col[e[0]]!=col[e[1]]}
            assert {E[l] for l in c if l>0}==want and len(c)==len(want)+1 and [Z[-l] for l in c if l<0]==[v]
        else: assert not any(-l in Z for l in c)
    tot+=len(cl);cases.setdefault(r,set()).add(tuple(pat))
for r,S in sorted(cases.items()):
    need={t for t in itertools.product(range(3),repeat=3) if t[1]<=t[2] and all(t.count(c)<=(r+1 if c==0 else r) for c in range(3))}
    assert S==need,(r,need-S);print('r',r,'cases',len(S),'= all placements up to x3<->x4')
print('clauses checked',tot)
