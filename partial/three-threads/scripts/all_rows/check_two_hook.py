"""exact check of the contiguity identities behind the two-row and hook theorems, on integers"""
from hooks import *
n=0
for b in range(1,31):
    for a in range(b+2,b+32):
        K,A,B,H=KAB((a,b));s=a-b
        # t(a+1)s(s-1) B = -(t-1)(s(s-1)(s+1)t+2b) K + alpha-part A ; test: polynomial combination divisible by A with the predicted multiplier
        # alpha = W(K,B)/W(K,A) = b (s(s+1)t-2)/(t s (a+1)(s-1)) -> multiply by t s(a+1)(s-1)
        L=[0]+[ (a+1)*s*(s-1)*x for x in B]
        R1=mul([2*b, s*(s-1)*(s+1)-2*b, -s*(s-1)*(s+1)],K);R2=mul([-2*b, b*s*(s+1)],A)
        assert strip(L)==strip(add(R1,R2)),(a,b);n+=1
print('two-row relation exact:',n)
m=0
for p in range(0,31):
    for q in range(0,31):
        K,A,B,H=KAB((p+2,)+(1,)*(q+1)); 
        # corner c=arm: A=n(p,q+1); (p+1)B=(q+1)A+(p-q)(1-t)K
        assert strip([(p+1)*x for x in B])==strip(add([(q+1)*x for x in A],mul([p-q,q-p],K))),(p,q);m+=1
print('hook relation exact:',m)
