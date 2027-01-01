"""Extremal genuine counterexamples with a=m-2 (raised caps, built without the author's modules) are put, vertex by vertex, into the patterned encoding pat.build of runb1.py.
Three modes: perm = an actual order of accessibility with scrambled class labels; ANYACC with scrambled labels; reversed sorting (negative control)."""
import itertools as it,random,sys,time
from collections import Counter
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
import cntm,pat
from near import Near
from n_accept import parts,state
def main(m,r,seed,tl):
    R=random.Random(seed);n=(m-1)*r+1;p=m-1;c=m-2;ALL=list(parts(list(range(n)),[r+1]+[r]*(p-1)));FP=[(z,k) for z in range(n) for k in parts([v for v in range(n) if v!=z],[r]*p)]
    var={};nv=0
    for e in it.combinations(range(n),2): nv+=1;var[e]=nv
    z={v:nv+v+1 for v in range(n)};nv+=n;st=Counter();t0=time.time();pats=set()
    base=[[z[v] for v in range(n)]]+[[-z[v]]+[var[e] for q in k for e in it.combinations(q,2)] for v,k in FP]
    K0=[range(r+1)]+[range(r+1+i*r,r+1+i*r+r) for i in range(p-1)]
    while time.time()-t0<tl:
        hv=R.sample(range(n),m-1);bd=tuple(sorted((2*m-2-i+R.choice((0,1,2)) if i<m else m-1+R.choice((0,1,2)) for i in range(2,m+1)),reverse=True));cap={v:m-2 for v in range(n)};cap.update(zip(hv,bd))
        cl=list(base);top=nv
        for v in range(n):
            L=[var[tuple(sorted((v,u)))] for u in range(n) if u!=v]+[-z[v]]
            if cap[v]+1<len(L): q=CardEnc.atmost(L,cap[v]+1,top,encoding=EncType.seqcounter);top=max(top,q.nv);cl+=q.clauses
        cl+=[[-var[e]] for q in K0 for e in it.combinations(q,2)]
        # ask for a chain of accessible classes 1..c, so that a=m-2 is met
        for i in range(1,c+1):
            w=[]
            for v in K0[i]:
                top+=1;w.append(top);cl.append([-top,z[v]] if i==1 or R.random()<.3 else [-top]+[z[v]]) if i==1 else cl.extend([[-top,-var[tuple(sorted((v,u)))]] for u in K0[R.randint(1,i-1)]])
            cl.append(w)
        s=Cadical153(bootstrap_with=cl);ok=s.solve(assumptions=[R.choice((1,-1))*x for x in R.sample(sorted(var.values()),6)]) or s.solve()
        if not ok: st['none']+=1;continue
        M=set(x for x in s.get_model() if x>0);adj=[set() for _ in range(n)]
        for (a,b),x in var.items():
            if x in M: adj[a].add(b);adj[b].add(a)
        Z={v for v in range(n) if z[v] in M};full=lambda v:len(adj[v])+(v not in Z)>=cap[v]+1
        while True:
            L=[v for v in Z if not full(v)]
            if len(Z)>1 and L: Z.remove(R.choice(L));continue
            best=None
            for k in ALL:
                if any(b in adj[a] for q in k for a,b in it.combinations(q,2)): continue
                ac=state(k,adj,Z);w=(len(ac),sum(cap[v] for i in ac for v in k[i] if v in hv))
                if best is None or w>best[0] or (w==best[0] and R.random()<.3): best=(w,k,ac)
            k=best[1];own={v:i for i,q in enumerate(k) for v in q};P=[(a,b) for a,b in it.combinations(range(n),2) if own[a]!=own[b] and b not in adj[a] and not full(a) and not full(b)]
            if not P: break
            a,b=R.choice(P);adj[a].add(b);adj[b].add(a)
        (a_,_),k,ac=best
        if a_<c: st['a<m-2']+=1;continue
        st['extremal']+=1;cntm.bounds=lambda mm,D={i+2:b+1 for i,b in enumerate(bd)}:D
        for mode in ('perm','any','reversed'):
            rev=mode!='reversed';sg=list(range(c));R.shuffle(sg)          # label of the i-th accessible class
            if mode=='any': perm=None;where={sg[i]:sg[i]+1 for i in range(c)}
            else: perm=[0]*c;[perm.__setitem__(sg[i],i+1) for i in range(c)];perm=tuple(perm);where={q:perm[q] for q in range(c)}
            lab={v:sg[i] for i in range(c) for v in k[ac[i]]};lab.update({v:c for v in k[0]});loc={i+2:lab[v] for i,v in enumerate(hv)}
            typ={};bad=False
            for y in k[0]:
                if y in hv: continue
                t=[];pr=[]
                for q in range(c):
                    N_=[v for v in adj[y] if lab[v]==q]
                    if len(N_)!=1: bad=True;break
                    pr.append(N_[0]);t.append(hv.index(N_[0])+2 if N_[0] in hv else 0)
                if bad: break
                typ[y]=(tuple(t),pr)
            if bad: st['2.1 fails']+=1;print('2.1 FAILS',m,r,bd);break
            ct=Counter(t for t,_ in typ.values());Near.ANYACC=perm is None;Near.CARD=True;N=pat.build(m,r,loc,ct,2,perm=perm)
            if N is None: st['NOFIT '+mode]+=1;print('NOFIT',mode,m,r,bd);continue
            key=lambda v:tuple(h in adj[v] for h in hv if lab[h]!=lab[v]);pos=dict(zip(hv,N.H));fr={i:[v for v in N.C[i] if v not in N.H] for i in range(c+1)}
            ys=sorted(sorted(typ,key=lambda y:tuple(x for q in range(c) if typ[y][0][q]==0 for x in key(typ[y][1][q])),reverse=rev),key=lambda y:typ[y][0]);pos.update(zip(ys,fr[0]));pt=[0]*c;don=set(hv)
            for y in ys:
                for q in range(c):
                    if typ[y][0][q]==0:
                        v=typ[y][1][q]
                        if v not in pos: pos[v]=fr[where[q]][pt[q]];pt[q]+=1;don.add(v)
                        else: st['shared normal partner']+=1
            for q in range(c): pos.update(zip(sorted([v for v in lab if lab[v]==q and v not in don],key=lambda v:(v in Z,)+key(v),reverse=rev),fr[where[q]][pt[q]:]))
            A=[(x if b in adj[a] else -x) for a,b in it.combinations(range(n),2) for x in [N.var.get((pos[a],pos[b]))] if x]+[(N.z[pos[v]] if v in Z else -N.z[pos[v]]) for v in range(n)]
            S=Cadical153(bootstrap_with=N.cl);ok=S.solve(assumptions=A);st[mode+(' accepted' if ok else ' REJECTED')]+=1;S.delete()
            if mode=='perm': pats.add((tuple(loc.items()),tuple(sorted(ct.items()))))
            if not ok and rev: print('REJECTED',mode,m,r,bd,loc,dict(ct),Z,adj)
    print(m,r,dict(st),len(pats),'patterns',flush=True)
if __name__=='__main__': main(*map(int,sys.argv[1:4]),float(sys.argv[4]))
