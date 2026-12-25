import sympy as sp, itertools
m,x,y,z,s=sp.symbols('m x y z s')
# rows l1>=l2>=l3. Omega(m+1)=det C(l_i+m, m+i-j). Row i factor: (l_i+m)!/((m+i-1)!(l_i-i+r)!) ; entry i,j -> prod_{t=1}^{j-1}(m+i-t) * prod_{q=j+1}^{r}(l_i-i+q)
def G(l):
    r=len(l)
    M=sp.Matrix(r,r,lambda i,j: sp.prod([m+(i+1)-t for t in range(1,j+1)])*sp.prod([l[i]-(i+1)+q for q in range(j+2,r+1)]))
    return sp.expand(M.det(method='berkowitz'))
def cone(g,e,u,v):
    # g(m)=sum c_i (m+u)^i (m+v)^(e-i): m+u=(v-u)s/(1-s), m+v=(v-u)/(1-s)
    d=v-u; h=sp.expand(sp.cancel(sp.together(g.subs(m,d*s/(1-s)-u)*(1-s)**e)))
    p=sp.Poly(h,s); return [sp.expand(p.coeff_monomial(s**i)) for i in range(e+1)]   # = d^e c_i
if __name__=="__main__":
    l3=x+3;l=(l3+y+z,l3+y,l3)
    g=G(l); P=sp.Poly(g,m); print('degree',P.degree(),'lead',sp.factor(P.LC()))
    for u,v in ((2,l3+1),(1,l3+1),(0,l3+1),(2,l3)):
        cs=cone(g,3,sp.Integer(u),v); print('u,v',u,v)
        for i,c in enumerate(cs):
            q=sp.Poly(c,x,y,z); neg=[t for t in q.terms() if t[1]<0]; print('  c',i,'terms',len(q.terms()),'negative',len(neg),neg[:4], sp.factor(c) if i in(0,3) else '')
