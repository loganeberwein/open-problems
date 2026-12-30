"""rule test: for order top->bottom or bottom->top the polynomials X_i=N_{l-c_i,{c_1..c_{i-1}}} are pairwise compatible"""
from order import *
import random
def both(l):
    cs=corners(l);res=[]
    for o in (cs,cs[::-1]):
        L=[roots(GG(l,(c,),tuple(sorted(o[:i])))) for i,c in enumerate(o)]
        res.append(all(x is not None for x in L) and all(comp(a,b) for a,b in itertools.combinations(L,2)))
    return res
if __name__=="__main__":
    R=collections.Counter();N=int(sys.argv[1]);bad=[]
    for n in range(6,N+1):
        for k in range(3,n+1):
            for l in parts(n,k):
                m=len(corners(l))
                if m<3: continue
                r=both(l);R[m,'down',r[0]]+=1;R[m,'up',r[1]]+=1;R[m,'one of them',any(r)]+=1
                if not any(r):bad.append(l)
    print('all shapes with >=3 corners, |l|<=',N);[print(k,v) for k,v in sorted(R.items(),key=str)];print('neither:',len(bad),bad[:10])
    random.seed(7);R=collections.Counter();bad=[];import time;T=time.time()
    while time.time()-T<float(sys.argv[2]):
        k=random.randint(3,6);l=tuple(sorted((random.randint(1,14) for _ in range(k)),reverse=True));m=len(corners(l))
        if m<3 or sum(l)>50:continue
        r=both(l);R[m,any(r)]+=1
        if not any(r):bad.append(l)
    print('random shapes, 3-6 rows, <=50 cells',dict(R),bad[:10])
