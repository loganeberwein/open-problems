#!/usr/bin/env python3
"""Parallel step test.  Usage:
  python3 run_step.py --k 8 --table "{5:14,7:13,9:15,('r',0):15,('r',1):16,('r',2):14}" \
      [--rmax auto] [--workers N] [--no-real] [--triple] [--out survivors_k8.jsonl]
Writes one JSON object per surviving split to --out, a summary to stdout and to <out>.summary.json.
Survivor fields: r, cls_H (m of H: int if <=9, else [\"r\",j] = any m>=11 with m=j mod 3), D_H, iso,
comps ([D, cls] per component), sizes (reduced constraint sizes: P1..P3 then R-edges, after isolated
vertices), traces (traces[i][l] = |constraint l  meet  V(C_i)|), leaf (True if some component is a single edge)."""
import argparse, ast, json, os, sys, time, itertools, multiprocessing as mp
import steplib as S
def init(k,tab,fl): S.configure(k,tab,fl)
def work(item):
    r,cH,D,iso,cs,s,first=item
    f=S.analyse_cp if S.FL.get('CP') else S.analyse
    return [(r,cH,D,iso,cs,s,tr) for tr in f(cs,s,D,first)]
def J(c): return list(c) if isinstance(c,tuple) else c
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--k',type=int,required=True); ap.add_argument('--table',required=True)
    ap.add_argument('--rmax',default='auto'); ap.add_argument('--workers',type=int,default=os.cpu_count())
    ap.add_argument('--no-real',action='store_true'); ap.add_argument('--no-three',action='store_true')
    ap.add_argument('--triple',action='store_true',help='also use the UNPROVED three-class exchange gadget')
    ap.add_argument('--real-max-m',type=int,default=5,help='apply REAL to components with at most this many edges (3,5,7)')
    ap.add_argument('--no-exch',action='store_true')
    ap.add_argument('--items-from',default=None,help='only re-analyse the items (splits) that appear in this survivor file')
    ap.add_argument('--cp',action='store_true',help='enumerate trace matrices with CP-SAT (same filters, much faster at r>=1)')
    ap.add_argument('--out',default=None)
    a=ap.parse_args()
    TAB=ast.literal_eval(a.table)
    FL=dict(HALL=True,PAIR=True,LEAF=True,THREE=not a.no_three,REAL=not a.no_real,TRIPLE=a.triple,REAL_MAX_M=a.real_max_m,EXCH=not a.no_exch,CP=a.cp)
    S.configure(a.k,TAB,FL)
    for c,v in S.L.items():
        if (v+a.k*S.resm(c))%3: sys.exit(f'table entry {c}:{v} has the wrong residue: need D = -k*m (mod 3)')
    if a.rmax=='auto':
        Lmin=min(S.L.values()); Dmax=max(S.L[c] for c in [5,7,9]+[('r',j) for j in range(3)])-1
        rmax=0
        while (rmax+3)*Lmin<=Dmax+3*a.k-3+a.k*(rmax+1): rmax+=1
    else: rmax=int(a.rmax)
    out=a.out or f'survivors_k{a.k}.jsonl'
    t0=time.time(); summary=dict(k=a.k,table={str(c):v for c,v in S.L.items()},filters=FL,rmax=rmax,per_r={})
    with open(out,'w') as f, mp.get_context('spawn').Pool(a.workers,initializer=init,initargs=(a.k,TAB,FL)) as pool:
        for r in range(rmax+1):
            items=[(r,)+it for it in S.run(r)]
            if a.items_from:
                keep=set()
                for l in open(a.items_from):
                    q=json.loads(l)
                    if q['r']==r: keep.add(json.dumps([q['cls_H'],q['D_H'],q['iso'],q['comps'],q['sizes']]))
                items=[it for it in items if json.dumps([J(it[1]),it[2],it[3],[[d,J(c)] for d,c in it[4]],list(it[5])]) in keep]
            n=nl=0
            sub=[it+(f,) for it in items for f in S.first_columns(it[4],it[5])]
            for res in pool.imap_unordered(work,sub,chunksize=1):
                for (r_,cH,D,iso,cs,s,tr) in res:
                    leaf=any(c[1]==1 for c in cs)
                    n+=1; nl+=not leaf
                    f.write(json.dumps(dict(r=r_,cls_H=J(cH),D_H=D,iso=iso,comps=[[d,J(c)] for d,c in cs],
                                            sizes=list(s),traces=[list(x) for x in tr],leaf=leaf))+'\n')
                f.flush()
            summary['per_r'][r]=dict(items=len(items),survivors=n,nonleaf=nl,seconds=round(time.time()-t0))
            print(json.dumps({'r':r,**summary['per_r'][r]}),flush=True)
    summary['seconds']=round(time.time()-t0)
    json.dump(summary,open(out+'.summary.json','w'),indent=1)
    print('SUMMARY',json.dumps(summary),flush=True)
if __name__=='__main__': main()
