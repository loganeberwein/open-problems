import sympy as sp
from sym4b import Gdet,div,m,x,y,z,l1,l2,l3,l
h2=div(Gdet((l1,l2,l3,sp.Integer(2))),(m+3))
a,b,c=m+l1+1,m+l2+1,m+l3+1
F=lambda e:sp.factor(sp.cancel(e))
def solve2():
    q=lambda e:sp.cancel(e)
    s0=F(h2.subs(m,-l1-1)/((m+1)**3*(m+2)**2).subs(m,-l1-1)); R=q((h2-s0*(m+1)**3*(m+2)**2)/a)
    # R = s1 (m+1)^3(m+2)+s2 (m+1)^2(m+2) b + [s3 (m+1)^2+s4 (m+1)(m+3)+s5(m+2)(m+3)] b c
    s5=F(R.subs(m,-1)/(2*l2*l3)); R=q((R-s5*(m+2)*(m+3)*b*c)/(m+1))
    # R = s1 (m+1)^2(m+2)+s2(m+1)(m+2)b+[s3(m+1)+s4(m+3)]bc
    s4=F(R.subs(m,-1)/(2*l2*l3)); R=q((R-s4*(m+3)*b*c)/(m+1))
    # R = s1 (m+1)(m+2)+s2(m+2)b+s3 b c
    s3=F(R.subs(m,-2)/((l2-1)*(l3-1))); R=q((R-s3*b*c)/(m+2))
    s2=F(R.subs(m,-1)/l2); s1=F(q((R-s2*b)/(m+1)))
    s=[s0,s1,s2,s3,s4,s5]
    B=[(m+1)**3*(m+2)**2,(m+1)**3*(m+2)*a,(m+1)**2*(m+2)*a*b,(m+1)**2*a*b*c,(m+1)*(m+3)*a*b*c,(m+2)*(m+3)*a*b*c]
    assert sp.expand(sp.cancel(h2-sum(u*v for u,v in zip(s,B))))==0
    return s
if __name__=="__main__":
    import pickle
    s=solve2();pickle.dump(s,open('s42.pkl','wb'))
    subs={'a>b>c>=3':(x+y+z+5,x+y+4,x+3),'a=b>c>=3':(x+y+4,x+y+4,x+3),'a>b=c>=3':(x+y+4,x+3,x+3),'a>b>c=2':(y+z+4,y+3,2),'a=b>c=2':(y+3,y+3,2),'a>b=c=2':(y+3,2,2)}
    for i,e in enumerate(s):
        n,d=sp.fraction(e);print('s%d'%i,'den',sp.factor(d),'num factors',[str(p)[:60] if len(str(p))<60 else 'deg%d,%d terms'%(sp.Poly(p,l1,l2,l3).total_degree(),len(sp.Poly(p,l1,l2,l3).terms())) for p,_ in sp.factor_list(n)[1]])
        for nm,v in subs.items():
            r=sp.fraction(sp.factor(sp.cancel(e.subs(dict(zip((l1,l2,l3),v)),simultaneous=True))))
            if r[0]==0:print('   ',nm,'zero');continue
            cn=sp.Poly(sp.expand(r[0]),x,y,z).coeffs();cd=sp.Poly(sp.expand(r[1]),x,y,z).coeffs()
            print('   ',nm,(min(cn)>=0 and min(cd)>0)or(max(cn)<=0 and max(cd)<0),'neg coeffs' if min(cn)*max(cn)<0 else '')
    print('l,l,l,2',sp.factor(h2.subs({l1:l,l2:l,l3:l})))
    print('a,a,2,2',sp.factor(h2.subs({l1:l,l2:l,l3:2})));print('a,2,2,2',sp.factor(h2.subs({l1:l,l2:2,l3:2})))
