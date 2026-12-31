import near,best,time
from collections import Counter
near.Near.CARD=True;c=Counter();T=time.time();L=[hp for a,hp in best.placements(6,5,(3,4)) if a==1 and hp[0]==1 and 1 not in hp[1:]];o=[]
for r in (2,3):
    for hp in L:
        if time.time()-T>420: c[r,'not run']+=1;continue
        N=near.Near(r,6,1,hp,(8,7,6,5,5))
        if not N.ok: c[r,'nofit']+=1;continue
        N.prepare(3);q=N.run(40)[0];c[r,q]+=1
print('m=6, a=1, only x2 in V:',dict(c),round(time.time()-T))
