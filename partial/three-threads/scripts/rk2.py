from math import factorial as F, comb
from functools import lru_cache
import itertools,sys,time
from mat import realrooted
def G3(A,B,C,n): # coefficient y^A z^B w^C in (1+y+z+w+yz+yw+zw)^n
    s=0
    for ab in range(min(A,B)+1):
        for ac in range(min(A-ab,C)+1):
            for bc in range(min(B-ab,C-ac)+1):
                rest=n-(A+B+C-ab-ac-bc)
                if rest<0: continue
                s+=F(n)//(F(ab)*F(ac)*F(bc)*F(A-ab-ac)*F(B-ab-bc)*F(C-ac-bc)*F(rest))
    return s
def pol(c,n):
    out=[];k=0
    while True:
        A,B,C=[x*k for x in c]
        if max(A,B,C)>n or A+B+C>2*n: break
        v=G3(A,B,C,n)*F(A)*F(B)*F(C)//F(k)**sum(c); out.append(v);k+=1
    return out
T=time.time();cnt=0;mn=(99,)
for s in range(3,40):
  for c in itertools.combinations_with_replacement(range(1,14),3):
    if sum(c)!=s: continue
    for n in range(max(max(c),(s+1)//2)*2, max(max(c),(s+1)//2)*2+ (24 if s<12 else 8)):
        p=pol(c,n);cnt+=1
        if len(p)>2:
            for k in range(1,len(p)-1): mn=min(mn,(p[k]**2/(p[k-1]*p[k+1]),c,n,k))
            if not realrooted(p): print("FAIL",c,n,p[:4],flush=True)
    if time.time()-T>150: break
  if time.time()-T>150: break
print(cnt,"last size",s,"min newton ratio",mn)
