import sys, itertools
from math import gcd
from collections import defaultdict
def lines(pts):
    L=defaultdict(set)
    for (x1,y1),(x2,y2) in itertools.combinations(pts,2):
        a=y2-y1;b=x1-x2;g=gcd(a,b);a//=g;b//=g
        if a<0 or (a==0 and b<0): a,b=-a,-b
        c=a*x1+b*y1
        L[(a,b,c)].update([(x1,y1),(x2,y2)])
    return L
def stats(pts):
    assert len(set(pts))==len(pts)
    L=lines(pts); from collections import Counter
    return Counter(len(v) for v in L.values())
if __name__=="__main__":
    for line in sys.stdin:
        if line.startswith("PTS"):
            pts=[tuple(map(int,t.split(','))) for t in line.split()[1:]]
            c=stats(pts); print("n=",len(pts),"line-size histogram",dict(sorted(c.items())),"max",max(c))
