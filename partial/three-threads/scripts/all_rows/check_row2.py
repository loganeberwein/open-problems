"""exact polynomial check of the uniform identity (15) for (a,a,b), corner in row 2, all shapes with 3 <= a, |l| <= 44"""
from check_identities import *
def ck(a,b):
    s=a-b;l=(a,a,b);A=(a,a-1,b);k=fmpq(1)/fmpq(prod(factorial(l[i]-i+2) for i in range(3)));q=lambda x,y:fmpq(x,y);NN=lambda x:fmpq_poly(fmpz_poly(N(x)))
    D=2*(a-1)*(a-2);al=fmpq_poly([q(1,1),-q(b*b*s-b*b+b*s*s+b*s-2*b+2*s*s-6*s+4,D)])
    be=-t*q(2*b*(s-1)*(3*b+s-2),D);ga=-(fmpq_poly([q(12*b*(b-1),D)])-t*q(b*a*s*(s*s-1),D))
    return (1-t)*NN(A)==al*NN(l)+k*(be*W(mset(l,[a+1,a+1,a+2]))+ga*W(mset(l,[0,1,a+1])))
print(Counter(ck(a,b) for a in range(3,23) for b in range(1,a) if 2*a+b<=44))
