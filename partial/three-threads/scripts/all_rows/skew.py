from hp import rr
from refined import ilseq
from base import *
import sys
def Ns(a,b,c):
    n=a+b-c;f=lambda m:C(a-c+m,m)*C(b+m,m)-C(a+m,m-1)*C(b-c+m,m+1)
    return numer([f(m) for m in range(n+1)],n)
assert Ns(4,2,0)==N((4,2))
first={}
for n in range(4,int(sys.argv[1])):
    for c in range(1,n):
        for b in range(c+1,n):
            a=n+c-b
            if a<=b:continue
            z=rr(Ns(a,b,c))
            if z is None:
                if 'real' not in first:first['real']=(a,b,c);print('not real-rooted',a,b,c,flush=True)
                continue
            for nm,(x,y) in dict(top=(a-1,b),bottom=(a,b-1)).items():
                w=rr(Ns(x,y,c))
                if (w is None or not ilseq(w,z)) and nm not in first:first[nm]=(a,b,c);print('deletion fails',nm,(a,b),'/',c,'size',n,flush=True)
print(first)
