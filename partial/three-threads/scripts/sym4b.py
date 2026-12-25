import sympy as sp
m,x,y,z,l1,l2,l3,l=sp.symbols('m x y z l1 l2 l3 l')
def Gdet(L):
    r=len(L)
    M=sp.Matrix(r,r,lambda i,j: sp.prod([m+(i+1)-t for t in range(1,j+1)])*sp.prod([L[i]-(i+1)+q for q in range(j+2,r+1)]))
    return sp.expand(M.det(method='berkowitz'))
div=lambda p,q:sp.expand(sp.cancel(sp.together(p)/q))
h=div(Gdet((l1,l2,l3,sp.Integer(1))),(m+2)*(m+3)); H=l1+1
A=[(m+1)**3*(m+2),(m+1)**3*(m+H),(m+1)**2*(m+l2+1)*(m+H),(m+1)*(m+l3+1)*(m+l2+1)*(m+H),(m+2)*(m+l3+1)*(m+l2+1)*(m+H)]
def solve():
    s=[0]*5; F=sp.factor; S=lambda e:F(sp.cancel(e))
    s[0]=S(h.subs(m,-H)/A[0].subs(m,-H)); R=sp.cancel((h-s[0]*A[0])/(m+H))
    s[4]=S(R.subs(m,-1)/(l3*l2)); R=sp.cancel((R-s[4]*(m+2)*(m+l3+1)*(m+l2+1))/(m+1))
    s[3]=S(R.subs(m,-1)/(l3*l2)); R=sp.cancel((R-s[3]*(m+l3+1)*(m+l2+1))/(m+1))
    s[2]=S(R.subs(m,-1)/l2); s[1]=S(sp.cancel((R-s[2]*(m+l2+1))/(m+1)))
    assert sp.expand(sp.cancel(h-sum(a*b for a,b in zip(s,A))))==0
    return s
if __name__=="__main__":
    s=solve()
    for i,c in enumerate(s):
        print('s',i,c)
        for nm,sub in (('l1>l2',{l1:x+y+z+3,l2:x+y+2,l3:x+2}),('l1=l2>l3',{l1:x+y+3,l2:x+y+3,l3:x+2})):
            n,d=sp.fraction(sp.factor(sp.cancel(c.subs(sub,simultaneous=True))));
            if n==0: print('   ',nm,'zero');continue
            cn=sp.Poly(sp.expand(n),x,y,z).coeffs();cd=sp.Poly(sp.expand(d),x,y,z).coeffs()
            print('   ',nm,'manifest',(min(cn)>=0 and min(cd)>0) or (max(cn)<=0 and max(cd)<0))
    print('l,l,l,1: ',sp.factor(h.subs({l1:l,l2:l,l3:l})))
