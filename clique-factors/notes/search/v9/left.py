import json,pickle
from collections import Counter
for m in (5,6):
    c=m-2;L=[json.loads(l) for l in open(f'../v8/b1_m{m}.jsonl')];keep=[];h=0
    for (mm,r,loc),ct,o in L:
        b=sum(q==c for q in loc)
        if b<3: continue
        if b==3 and any(not any(t) and k for t,k in ct): continue      # beta=3: every normal y has a high partner
        keep.append((r,b,sum(k for t,k in ct)));h+=sum(a['hints'] for a in o if a!='nofit')
    print('m',m,'patterns',len(L),'-> beta>=3 and p>=1 (beta=3):',len(keep),'hints',h,'by (beta,r)',sorted(Counter((b,r) for r,b,_ in keep).items()))
