"""Lemmas 1.1, 1.2, 1.4 (and 1.3) for general m: SAT over all graphs, only the caps the lemma uses; finishes added lazily (UNSAT is a proof, SAT is checked complete)."""
import itertools as it,sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
class G:
    def __init__(s,m,r):
        s.m,s.r=m,r;s.n=(m-1)*r+1;s.nv=0;s.cl=[];s.C=[list(range(r+1))]+[list(range(r+1+i*r,r+1+(i+1)*r)) for i in range(m-2)]
        s.own={v:i for i,c in enumerate(s.C) for v in c}
        s.E={(u,v):s.new() for u,v in it.combinations(range(s.n),2) if s.own[u]!=s.own[v]};s.Z={v:s.new() for v in range(r+1,s.n)}
        s.cl.append(list(s.Z.values()));s.V=s.C[1:];s.X0=s.C[0]
        for y in s.X0:
            for c in s.V: s.cl.append([s.e(y,v) for v in c])
        k=m-2;s.meet=[s.orv([s.Z[v] for v in c]) for c in s.V]
        s.miss={(v,j):s.andv([-s.e(v,d) for d in s.V[j]]) for i,c in enumerate(s.V) for v in c for j in range(k) if j!=i}
        s.arc={(i,j):s.orv([s.miss[v,j] for v in s.V[i]]) for i in range(k) for j in range(k) if i!=j}
        s.reach={}
        for S in it.chain.from_iterable(it.combinations(range(k),q) for q in range(1,k+1)):     # reach[i,S]: path from i to Z inside S
            for i in S:
                R=tuple(x for x in S if x!=i);s.reach[i,S]=s.orv([s.meet[i]]+[s.andv([s.arc[i,j],s.reach[j,R]]) for j in R])
        for i in range(k): s.cl.append([s.reach[i,tuple(range(k))]])
    def new(s): s.nv+=1;return s.nv
    def e(s,u,v): return s.E[min(u,v),max(u,v)]
    def orv(s,L):
        o=s.new();s.cl.append([-o]+L);s.cl+=[[o,-l] for l in L];return o
    def andv(s,L):
        o=s.new();s.cl.append([o]+[-l for l in L]);s.cl+=[[-o,l] for l in L];return o
    def outlet(s,z):
        i=s.own[z]-1;k=s.m-2;R=tuple(x for x in range(k) if x!=i)
        return s.orv([s.Z[z]]+[s.andv([s.miss[z,j],s.reach[j,R]]) for j in R])
    def card(s,L,k,kind='eq'):
        c=(CardEnc.equals if kind=='eq' else CardEnc.atmost)(L,k,s.nv,encoding=EncType.seqcounter);s.nv=max(s.nv,c.nv);s.cl+=c.clauses
    def solo(s,y,z): s.cl.append([s.e(y,z)]);s.cl+=[[-s.e(y,v)] for v in s.C[s.own[z]] if v!=z]
    def one(s,v,c): s.card([s.e(v,x) for x in c],1)
    def cap(s,v,d): s.card([s.e(v,x) for x in range(s.n) if s.own[x]!=s.own[v]]+([-s.Z[v]] if v in s.Z else []),d+1,'le') if v in s.Z else s.card([s.e(v,x) for x in range(s.n) if s.own[x]!=s.own[v]],d,'le')
    def finish(s,A,zs):
        for z in zs:
            vs=sorted([v for v in range(s.n) if v!=z],key=lambda v:-len(A[v]));cnt=[0]*(s.m-1);cls=[set() for _ in cnt]
            def rec(i):
                if i==len(vs): return True
                v=vs[i];o=s.own[v]
                for c in [o]+[x for x in range(s.m-1) if x!=o]:
                    if cnt[c]<s.r and not(cls[c]&A[v]):
                        cls[c].add(v);cnt[c]+=1
                        if rec(i+1): return True
                        cls[c].discard(v);cnt[c]-=1
                return False
            if rec(0): return z,cls
    def run(s,name,expect):
        t=time.time();S=Cadical153(bootstrap_with=s.cl);k=0
        while S.solve():
            M=set(x for x in S.get_model() if x>0);A=[set() for _ in range(s.n)]
            for (u,v),x in s.E.items():
                if x in M: A[u].add(v);A[v].add(u)
            f=s.finish(A,[v for v,x in s.Z.items() if x in M])
            if not f: res='SAT';break
            k+=1;S.add_clause([-s.Z[f[0]]]+[s.E[p] for c in f[1] for p in it.combinations(sorted(c),2) if p in s.E])
            if time.time()-t>LIM: res='timeout';break
        else: res='UNSAT'
        print(f"m={s.m} r={s.r} {name}: {res}{'' if res==expect else '   <<< expected '+expect} ({k} cuts, {time.time()-t:.0f}s)",flush=True)
LIM=90
def withy(m,r):
    p=G(m,r);[p.one(0,c) for c in p.V];z=p.V[0][0];p.solo(0,z);return p,z
if __name__=='__main__':
  for m,r in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]:
    p,z=withy(m,r);p.run("control 1.1","SAT")
    p,z=withy(m,r);p.cl.append([p.outlet(z)]);p.run("1.1 partner is an outlet or in Z","UNSAT")
    p,z=withy(m,r);p.cl.append([p.miss[z,1]]);p.run("1.1 partner misses a class","UNSAT")
    def two():
        p,z=withy(m,r);[p.one(z,c) for c in p.V[1:]];p.card([p.e(z,x) for x in p.X0],1);u=p.V[1][0];p.solo(z,u);p.cl.append([-p.e(0,u)]);p.cap(u,m-2);return p,z,u
    p,z,u=two();p.run("control 1.2","SAT")
    p,z,u=two();a=p.andv([-p.e(u,x) for x in p.X0]);t=p.orv([p.andv([p.e(u,v),p.e(u,w)]+[-p.e(u,x) for x in p.V[0] if x not in(v,w)]) for v,w in it.combinations(p.V[0],2)])
    ones=[p.orv([p.andv([p.e(u,v)]+[-p.e(u,x) for x in c if x!=v]) for v in c]) for c in p.V[2:]];p.cl.append([-a,-t,p.Z[u]]+[-o for o in ones]);p.run("1.2 shape of u","UNSAT")
    if m>4:
        p,z,u=two();t=p.V[2][0];p.cl.append([p.e(u,t)]);[p.one(1,c) for c in p.V];p.solo(1,t);p.card([p.e(t,x) for x in p.X0],1);[p.one(t,c) for i,c in enumerate(p.V) if i!=2];p.run("1.2 V_k-neighbour of u is a normal partner","UNSAT")
    p,z=withy(m,r);[p.one(1,c) for c in p.V];p.solo(1,z);p.card([p.e(z,x) for x in p.X0],2);p.run("1.4 N(x)=2","UNSAT")
