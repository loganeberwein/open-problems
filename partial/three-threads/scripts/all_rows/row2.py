from refined import *
from corner_all import Np
import sys
M=int(sys.argv[1]);R=collections.Counter();mm={}
def rt(l):
    if l not in mm:mm[l]=roots(Np(l))
    return mm[l]
for a in range(2,M):
    for b in range(1,a):
        for l,rs in (((a,a,b),(1,2)),((a,b,b),(0,2))):
            if sum(l)>M:continue
            for r in rs:R[('aab' if l[0]==l[1] else 'abb'),r+1,ilseq(rt(rem(l,r)),rt(l))]+=1
print('N_{l-c} << N_l, two-corner three-row shapes, |l| <=',M,dict(R))
