from sympy import *
t,p,q,i=symbols('t p q i')
# n(x,y)=sum C(x,i)C(y,i)t^i ; K=n(p,q),A=n(p,q+1),B=n(p+1,q); reference F=n(p+1,q+1), a=p+1,b=q+1
a,b=p+1,q+1
def th(w):
    u,v=w  # theta^2 F = t(theta-a)(theta-b)F
    return (t*diff(u,t)+v*t*a*b/(1-t),u+t*diff(v,t)-v*t*(a+b)/(1-t))
def ap(r):
    w=(Integer(1),Integer(0));s=[0,0]
    for c in Poly(expand(r),i).all_coeffs()[::-1]: s=[s[0]+c*w[0],s[1]+c*w[1]];w=th(w)
    return [factor(x) for x in s]
A=ap((a-i)/a);B=ap((b-i)/b);K=ap((a-i)*(b-i)/(a*b))
A,B=B,A # A=n(p,q+1) removes from a
A,B=B,A
det=lambda x,y:factor(x[0]*y[1]-x[1]*y[0])
al=factor(det(K,B)/det(K,A));be=factor(-det(A,B)/det(K,A))
print('B=al*A+be*K',al,be,' 1-t-be=',factor(1-t-be))
g=factor(1-t-be);print('form coeffs',al,factor(be-1-al),g,'disc',factor((be-1-al)**2-4*al*g))
print('W(K,A)',det(K,A),' W(K,B)',det(K,B))
