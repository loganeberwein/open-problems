import sound,fixb,random
from near import Near
from pysat.solvers import Cadical153
random.seed(1);bd=(7,6,6,5);hp=(1,0,1,2);r=3;fixb.BD=bd;Near.CARD=True
for sd in range(83):
    N=Near(r,5,2,hp,bd);N.prepare(3);v=sorted(N.var);A=[random.choice((1,-1))*N.var[k] for k in random.sample(v,4)]
    if sd==82: R=N.run(20,seed=sd,assume=A)
conf,loc,E,leaf,s=sound.analyse(r,hp,bd,R[2],R[3]);print(conf,loc,E,leaf,s,'Z',R[2],'H',N.H)
ed=R[3];adj={v:set() for v in range(N.n)}
for a,b in ed: adj[a].add(b);adj[b].add(a)
for v in range(N.n): print(v,'class',N.col[v],'H' if v in N.H else '','Z' if v in R[2] else '',sorted(adj[v]))
Near.N1=False
for card in (True,False):
    Near.CARD=card
    for o in (False,'A','B'):
        M=fixb.build(r,''.join(loc.values()),E,(3,),s,3,True,False,order=o);print('card',card,o,M.hp,M.run(60)[0])
        M=fixb.build(r,''.join(loc.values()),E,(3,),s,3,False,False,order=o);print('   no chain clause',M.run(60)[0])
print('---- clause that kills the sample')
M=fixb.build(r,''.join(loc.values()),E,(3,),s,3,False,False,order=False);print(M.hp,M.H,[sorted(M.C[c]) for c in range(4)])
es={frozenset(e) for e in ed};val={}
for (x,y),v in M.var.items(): val[v]=frozenset((x,y)) in es
for v in range(M.n): val[M.z[v]]=v in R[2]
S=Cadical153(bootstrap_with=M.cl);print('solve with assumptions',S.solve(assumptions=[v if t else -v for v,t in val.items()]));core=S.get_core()
print('core',core and [(('edge',M.inv[abs(l)]) if abs(l) in M.inv else ('Z',M.z.index(abs(l))),l>0) for l in core]);cs={abs(l):l>0 for l in core or []}
for c in M.cl:
    if all(abs(l) in val and val[abs(l)]!=(l>0) for l in c): print('falsified',[(M.inv.get(abs(l),('z',)),l>0) for l in c],[t[1] for t in M.static if t[0]==c][:1])
