import random,time,ctl61b,sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from best import placements
P=[hp for a,hp in placements(6,5,(3,4)) if a==1];rng=random.Random(9)
for r,n in ((3,40),(4,30),(5,24),(6,16),(7,12),(8,12)):
    S=rng.sample(P,n);T=time.time()
    with ProcessPoolExecutor(2) as ex: O=list(ex.map(ctl61b.job,[(r,hp,(3,) if r<=5 else (2,),12) for hp in S]))
    print('r',r,'sample',n,dict(Counter(x[1] for x in O)),'undecided',[x[0][1] for x in O if x[1] not in('UNSAT','nofit')][:8],round(time.time()-T),flush=True)
