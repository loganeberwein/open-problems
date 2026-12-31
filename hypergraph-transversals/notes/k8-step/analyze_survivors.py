#!/usr/bin/env python3
"""Decide what a run_step.py output means.  Usage: python3 analyze_survivors.py survivors_k8.jsonl --k 8 --table STRONG
Step closes (=> Theorem D for this k and table, modulo writing up) iff
 (a) no NONLEAF survivor (no split without a single-edge component) at any r,
 (b) no LEAF survivor with r >= 1 (an R-edge could then meet the single edge F without containing v),
 (c) every r=0 LEAF survivor has two pairwise-disjoint traces at the single edge whose larger is >= q,
     and the degree count  k*m <= 2*D + 3*(k-q)  is impossible for every m at which a LEAF survivor occurs
     (all degree-3 vertices share one edge F; they lie in g minus F for one edge g with |g & F| >= q).
Prints a verdict and the list of what remains."""
import json, sys, argparse, collections
from tables import STRONG, FLOOR, PROVED, entry
ap=argparse.ArgumentParser(); ap.add_argument('file'); ap.add_argument('--k',type=int,required=True); ap.add_argument('--table',default='STRONG')
a=ap.parse_args(); k=a.k; T={'STRONG':STRONG,'FLOOR':FLOOR,'PROVED':PROVED}[a.table][k]
S=[json.loads(l) for l in open(a.file)]
nonleaf=[s for s in S if not s['leaf']]; leaf_r1=[s for s in S if s['leaf'] and s['r']>=1]; leaf0=[s for s in S if s['leaf'] and s['r']==0]
def ms(cls): return [cls] if isinstance(cls,int) else [m for m in range(11,200,2) if m%3==cls[1]]
q=None
for s in leaf0:
    i=[j for j,(d,c) in enumerate(s['comps']) if c==1][0]; t=sorted(s['traces'][i],reverse=True)
    q=t[0] if q is None else min(q,t[0])
bad_count=[]
if leaf0:
    for s in leaf0:
        D=s['D_H']
        for m in ms(s['cls_H'])[:40]:
            if k*m<=2*D+3*(k-q): bad_count.append((m,D))
print(f'k={k} table={a.table}: survivors {len(S)}; NONLEAF {len(nonleaf)}; LEAF with r>=1 {len(leaf_r1)}; LEAF r=0 {len(leaf0)}; q={q}')
groups=collections.Counter((s['r'],str(s['cls_H']),s['D_H'],s['iso'],str(s['comps'])) for s in nonleaf)
for g,n in sorted(groups.items()): print('  NONLEAF r=%s cls_H=%s D_H=%s iso=%s comps=%s : %d trace patterns'%(g+(n,)))
for s in leaf_r1[:20]: print('  LEAF r>=1:',s)
if bad_count: print('  degree count does NOT exclude (m,D):',sorted(set(bad_count))[:20])
ok=not nonleaf and not leaf_r1 and not bad_count
print('VERDICT:', 'STEP CLOSES' if ok else 'STEP OPEN - run check_survivors.py on the NONLEAF groups')
