"""a=m-2: which partner patterns of the v8 count survive the size identity (beta = number of high vertices in X_0).  Uses the v8 pattern lists (all feasible patterns, r>=2)."""
import json,sys
from collections import Counter
import cntm
for m in (5,6):
    c=m-2;L=[json.loads(l) for l in open(f'../v8/b1_m{m}.jsonl')];n=Counter();left=Counter();v=Counter()
    for (mm,r,loc),ct,_ in L:
        beta=sum(q==c for q in loc);n[beta]+=1;idx=dict(zip(range(2,m+1),loc));s={x:0 for x in idx};ok=True
        for t,k in ct:
            for x in t:
                if x: s[x]+=k
        for i in range(c):
            H=[x for x in idx if idx[x]==i];M=sum(s[x] for x in H)+beta-1-len(H)
            if M<0 or (M==0 and all(s[x]>0 for x in H)): ok=False                     # outlet must be a non-partner
            if beta==0 and any(s[x]==2 for x in H): ok=False                             # 1.4: s=2 needs N>=3, N=s if beta=0
            for x in H:
                if s[x]==2 and x>=m-1: ok=False                                          # N<=2
        if ok: left[beta]+=1
    print('m',m,'patterns by beta',dict(sorted(n.items())),'surviving the size identity and 1.4',dict(sorted(left.items())))
