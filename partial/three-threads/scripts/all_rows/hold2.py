from hold import pts
from fib3 import *
from base import N,roots
def fails(l):
    z=roots(N(l));big=-max(x for x in z if x<0)   # smallest |zero|
    lo,hi=Q(1,10**7),Q(10**7)
    # bisect largest failing |t|
    if not pts(l,-hi):return big,None,z
    if pts(l,-lo):return big,0,z
    for _ in range(40):
        md=Q((float(lo)*float(hi))**.5).limit_denominator(10**9)
        if pts(l,-md):hi=md
        else:lo=md
    return big,float(hi),z
if __name__=="__main__":
    for a in (6,8,10,12,14,16,20):
        r=[]
        for b in range(4,a):
            big,f,z=fails((a,a,b));r.append((b,round(big,5),None if f is None else round(f,5),'OK' if f is not None and f<=big else 'x%d'%sum(1 for q in z if f is None or -q<f)))
        print(a,r,flush=True)
