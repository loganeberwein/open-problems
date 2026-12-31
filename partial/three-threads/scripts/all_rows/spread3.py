from spread2 import *
import random,time
def one(l):
    l,o=job(l);b=min(o,key=lambda x:round(x[0],9));return l,b[3],b[0],b[4],any(x[3] for x in o)
if __name__=="__main__":
    for l,p in (((9,6,5,5),(0,2,1)),((8,6,4,3,3),None),((6,4,3,2,1,1),None)):
        _,o=job(l);cs=corners(l);h=[l[c]+c for c in cs]
        for x in o:
            q=x[4]
            if all(h[q[i]]>=h[q[i+1]] for i in range(len(q)-1)):print(l,'height order',''.join(str(i+1) for i in q),'largest gap %.4f'%x[0],'good',x[3])
        b=min(o,key=lambda x:round(x[0],9));print(l,'least-gap order',''.join(str(i+1) for i in b[4]),'%.6f'%b[0],b[3])
    random.seed(11);S=set()
    while len(S)<700:
        k=random.randint(3,8);q=tuple(sorted((random.randint(1,12) for _ in range(k)),reverse=True))
        if len(corners(q)) in (3,4) and 28<=sum(q)<=45:S.add(q)
    with Pool(2) as p:O=p.map(one,sorted(S),4)
    print('random 3-4 corners, 28..45 cells:',len(O),'least-gap order good:',sum(x[1] for x in O),'fails',[(x[0],x[4]) for x in O if not x[1]][:8])
