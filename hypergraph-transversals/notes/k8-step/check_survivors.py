#!/usr/bin/env python3
"""For each NONLEAF survivor group, look for an actual hypergraph: connected, k-uniform, Delta<=3, m edges,
tau >= (m+1)/2 (hence critical, by Lemma 2.3), split at a degree-3 vertex with exactly these r and component edge counts,
and D < table(m).  Component classes ('r',j) are made concrete with the smallest m >= 11 in the class.
  FEASIBLE   -> the table entry at m is FALSE (and if 2D < 3k, Conjecture 12 itself fails at this k): a counterexample.
  INFEASIBLE -> this split type cannot occur below the table at that m: the survivor is spurious (add the solver
                certificate or a hand argument to the proof).
  UNKNOWN    -> time limit; rerun with a larger --tl.
Usage: python3 check_survivors.py survivors_k8.jsonl --k 8 --table STRONG --tl 3600 --workers 8"""
import json, argparse, collections, time
from tables import STRONG, FLOOR, PROVED, entry
import split9
ap=argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('--k',type=int,required=True)
ap.add_argument('--table',default='STRONG'); ap.add_argument('--tl',type=float,default=3600); ap.add_argument('--workers',type=int,default=8)
a=ap.parse_args(); k=a.k; T={'STRONG':STRONG,'FLOOR':FLOOR,'PROVED':PROVED}[a.table][k]
def conc(c): return c if isinstance(c,int) else min(m for m in range(11,40,2) if m%3==c[1])
seen=set()
rows=[json.loads(l) for l in open(a.file)]
rows.sort(key=lambda s: sum(conc(c) for d,c in s['comps'])+s['r'])
for s in rows:
    if s['leaf']: continue
    comps=tuple(sorted((conc(c) for d,c in s['comps']),reverse=True)); r=s['r']; m=sum(comps)+3+r
    if (r,comps) in seen: continue
    seen.add((r,comps)); Dmax=entry(T,k,m)-1
    t0=time.time(); d,st,sec,_=split9.solve(k,m,r,comps,Dmax=Dmax,workers=a.workers,tl=a.tl,minimize=False)
    tag='FEASIBLE' if d is not None and st.startswith(('OPTIMAL','FEASIBLE')) else st.split()[0]
    if tag!='FEASIBLE': d=None
    print(json.dumps(dict(k=k,r=r,comps=comps,m=m,table_m=Dmax+1,result=tag,D=d,conj12_violated=(d is not None and 2*d<3*k and tag=='FEASIBLE'),seconds=sec)),flush=True)
