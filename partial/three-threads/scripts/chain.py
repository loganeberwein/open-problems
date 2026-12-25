# closed form in the chain basis by successive division (Newton-type): G = c0 A0 + c1 A1 + c2 A2 + c3 A3
import sympy as sp
from r3 import G,m,x,y,z
l1,l2,l3=sp.symbols('l1 l2 l3')
g=G((l1,l2,l3))
def chain(H):
    a=[(m+1)**2*(m+2),(m+1)**2*(m+H),(m+1)*(m+l2+1)*(m+H),(m+l3+1)*(m+l2+1)*(m+H)]
    r=g;c=[0]*4
    c[0]=sp.factor(g.subs(m,-H)/a[0].subs(m,-H))
    h=sp.cancel((g-c[0]*a[0])/(m+H))
    c[3]=sp.factor(h.subs(m,-1)/(l3*l2)); h2=sp.cancel((h-c[3]*(m+l3+1)*(m+l2+1))/(m+1))
    c[2]=sp.factor(h2.subs(m,-1)/l2); c[1]=sp.factor(sp.cancel((h2-c[2]*(m+l2+1))/(m+1)))
    assert sp.expand(sp.cancel(g-sum(u*v for u,v in zip(c,a))))==0
    return c
for H in (l1+2,l1+1): print(H,*chain(H),sep='\n   ')
print('\npositivity for l1+1, with l3=x+s, l2=l3+y, l1=l2+z')
for s in (1,2,3):
    for i,c in enumerate(chain(l1+1)):
        for nm,sub in (('y>=0,z>=1',{l1:x+s+y+z+1,l2:x+s+y,l3:x+s}),('y>=1,z=0',{l1:x+s+y+1,l2:x+s+y+1,l3:x+s})):
            n,d=sp.fraction(sp.factor(c.subs(sub,simultaneous=True)))
            mn=lambda e:min(sp.Poly(sp.expand(e),x,y,z).coeffs()); mx=lambda e:max(sp.Poly(sp.expand(e),x,y,z).coeffs())
            ok=(n==0) or (mn(n)>=0 and mn(d)>0) or (mx(n)<=0 and mx(d)<0)
            print(s,'c',i,nm,'manifestly >=0:',ok, '' if ok else sp.factor(n/d))
