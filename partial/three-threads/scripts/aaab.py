import sympy as sp,itertools
from sym4b import Gdet,m
a,b,x,w=sp.symbols('a b x w')
c3=sp.expand(sp.cancel(Gdet((a,a,a,b))/(2*(m+a+1)**2*(m+a+2))))
def solve(F):
    s=sp.symbols('s0:4');e=sp.Poly(sp.expand(sum(k*sp.prod([m+t for t in f]) for k,f in zip(s,F))-c3),m)
    r=sp.solve(e.coeffs(),s,dict=True);return [sp.factor(r[0][k]) for k in s] if r else None
def man(e,sub):
    n,d=sp.fraction(sp.cancel(e.subs(sub,simultaneous=True)));
    if n==0:return True
    cn=sp.Poly(sp.expand(n),x,w).coeffs();cd=sp.Poly(sp.expand(d),x,w).coeffs();return (min(cn)>=0 and min(cd)>0)or(max(cn)<=0 and max(cd)<0)
hs=[a+1,a+2,a+3];n=0
for lo2 in ([1,1],[1,2]):
  for lo1 in ([1],[2]):
    for h1 in hs:
      for h2 in itertools.combinations_with_replacement(hs,2):
        for h3 in ([a+1,a+1,a+2],[a+1,a+2,a+2],[a+1,a+2,a+3]):
          F=[[1,1,2],lo2+[h1],lo1+list(h2),h3];s=solve(F)
          if s is None:continue
          r=[man(e,{a:w+x+4,b:w+3}) for e in s]
          if all(r):n+=1;print('OK',F,s if n<3 else '',flush=True)
          if n>5:raise SystemExit
print(n)
