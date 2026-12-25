from region import *
from flint import fmpq_mpoly_ctx
from fractions import Fraction as Q
def t(p,q,r,**k):  # gaps p,q,r in quarters of l4 ; variables scaled by 4 (signs over the reals are unaffected)
    d=4*W+12;c=d+(r*(W+3))+X;b=c+q*(W+3)+Y;a=b+p*(W+3)+Z   # 4*l_i
    P=[pw(v,16) for v in(a,b,c,d)];one4=[4**i for i in range(70)]
    for i in (5,4,3,2,1,0):
        D=max(sum(k) for k,_ in num[i]);R=ctx.constant(0)
        for k,cf in num[i]:R+=(cf*one4[D-sum(k)])*P[0][k[0]]*P[1][k[1]]*P[2][k[2]]*P[3][k[3]]
        n=[v for v in R.coeffs() if v<0]
        if n:return (i,len(n))
    return True
if __name__=="__main__":
    for tot in (4,5,6,7,8):
        print('l1-l3 >=',tot/4,'l4:',[((p,tot-1-p),t(p,tot-1-p,0)) for p in range(tot)],flush=True)
    for tot in (4,5,6):
        print('all gaps, sum >=',tot,[((p,q,tot-2-p-q),t(p,q,tot-2-p-q)) for p in range(tot-1) for q in range(tot-1-p)])
