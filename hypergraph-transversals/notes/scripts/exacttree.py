# Exact rational p3(v) = P(A_3(v)=0) for tree-like radius-3 neighbourhoods (Lemma G1, k=3).
# v has degree d0; each neighbour u (4 per edge) has degree d1; each distance-2 vertex w has degree d2 (homogeneous per type).
#   P(A_1(w)=1 | lam(w)=s) = (1-s^4)^(d2-1)                      (fresh edges, A_0 = 1 at distance 3)
#   b(t) = int_0^t (1-s^4)^(d2-1) ds                             (= P(w accepted at level 1 and earlier than t))
#   P(A_2(u)=1 | lam(u)=t) = (1 - b(t)^4)^(d1-1)
#   c(t) = int_0^t (1 - b(s)^4)^(d1-1) ds
#   p3(v) = 1 - int_0^1 (1 - c(t)^4)^d0 dt
from fractions import Fraction as Fr
import sys
def pmul(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: r[i+j]+=x*y
    return r
def ppow(a,k):
    r=[Fr(1)]
    for _ in range(k): r=pmul(r,a)
    return r
def psub1(a): r=[-x for x in a]; r[0]+=1; return r          # 1 - a
def pint(a): return [Fr(0)]+[x/(i+1) for i,x in enumerate(a)]  # int_0^t
def peval1(a): return sum(a)
def p3(d0,d1,d2):
    one_minus_s4=[Fr(1),0,0,0,Fr(-1)]
    b=pint(ppow(one_minus_s4,d2-1))
    c=pint(ppow(psub1(ppow(b,4)),d1-1))
    return 1-peval1(pint(ppow(psub1(ppow(c,4)),d0)))
if __name__=='__main__':
    for d0,d1,d2 in [tuple(map(int,a.split(','))) for a in sys.argv[1:]]:
        v=p3(d0,d1,d2); t=Fr(3,16)*(1+Fr(d0,5))
        print("d0=%d d1=%d d2=%d  p3 = %.12f   target %.4f   slack %+.6f   (exact rational, %d-digit denominator)"%(d0,d1,d2,float(v),float(t),float(t-v),len(str(v.denominator))),flush=True)
