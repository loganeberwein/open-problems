import pickle,itertools,sys,time
from flint import fmpz_mpoly_ctx,Ordering
c=fmpz_mpoly_ctx.get(('l1','l2','l3','l4'),Ordering.lex);l1,l2,l3,l4=c.gens();one=c.constant(1);zero=c.constant(0)
L=[l1,l2,l3,l4]
def pm(f,g):
    o=[zero]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):o[i+j]+=a*b
    return o
def det(M):
    n=len(M)
    if n==1:return M[0][0]
    r=[zero]
    for j in range(n):
        t=pm(M[0][j],det([q[:j]+q[j+1:] for q in M[1:]]));k=max(len(r),len(t));r=[(r[i] if i<len(r) else zero)+(-1)**j*(t[i] if i<len(t) else zero) for i in range(k)]
    return r
def ent(i,j):
    p=[one]
    for t in range(1,j+1):p=pm(p,[one*(i+1-t),one])
    k=one
    for q in range(j+2,5):k*=L[i]-(i+1)+q
    return [k*v for v in p]
def ev(f,x):
    r=zero
    for a in reversed(f):r=r*x+a
    return r
def dv(f,a):
    o=[zero]*(len(f)-1)
    for k in range(len(f)-1,0,-1):o[k-1]=f[k]-a*(o[k] if k<len(o) else zero)
    assert f[0]-a*o[0]==0;return o
def red(nums,den,facs):
    # cancel common factors in facs from list of numerators and factored denominator (dict)
    for f in facs:
        while den.get(f,0)>0:
            fv=F[f];q=[divmod(n,fv) for n in nums]
            if any(r!=0 for _,r in q):break
            nums=[a for a,_ in q];den[f]-=1
    return nums,den
E=l1-l4+4;P0=2*l1+2*l4+8   # q~ = E m + P0 = E(m+p)
qt=[P0,E];m=lambda a:[one*a,one]
F={'l1':l1,'l2':l2,'l3':l3,'l4':l4,'l1-1':l1-1,'l2-1':l2-1,'l3-1':l3-1,'l4-1':l4-1,'l1-2':l1-2,'l2-2':l2-2,'l3-2':l3-2,'E':E,'Q1':E*(l1+1)-P0,'Q2':E*(l2+1)-P0,'B':l1+3*l4+4}  # B = E(p-1)
def val(d):
    r=one
    for k,e in d.items():r*=F[k]**e
    return r
def solve():
    G=det([[ent(i,j) for j in range(4)] for i in range(4)]);G=G[:7]
    out=[];R=G;den={}
    base=pm(pm(m(1),m(1)),m(2))
    steps=[(pm(pm(base,m(3)),pm(qt,qt)),{'l1':2,'l1-1':1,'l1-2':1,'Q1':2},+1,l1+1),   # f(-L1)=l1^2 (1-l1)(2-l1) Q1^2 >0
           (pm(pm(base,m(3)),qt),{'l2':2,'l2-1':1,'l2-2':1,'Q2':1},-1,l2+1),
           (pm(base,m(3)),{'l3':2,'l3-1':1,'l3-2':1},+1,l3+1),
           (base,{'l4':2,'l4-1':1},-1,l4+1)]
    for f,dd,sg,Li in steps:
        assert ev(f,-Li)==sg*val(dd)
        n=sg*ev(R,-Li)           # s = n/(den*dd)
        d2=dict(den)
        for k,e in dd.items():d2[k]=d2.get(k,0)+e
        sn,sd=red([n],dict(d2),list(d2));out.append((sn[0],{k:e for k,e in sd.items() if e}))
        v=val(dd);k=max(len(R),len(f));R=[(R[i] if i<len(R) else zero)*v-(f[i] if i<len(f) else zero)*n for i in range(k)]
        while len(R)>1 and R[-1]==0:R.pop()
        R=dv(R,Li);R,den=red(R,d2,list(d2));den={k:e for k,e in den.items() if e}
        print('step',{k:v for k,v in den.items()},[len(r.coeffs()) for r in R],flush=True)
    R=R+[zero]*(3-len(R));assert len(R)==3
    # R/den = t4 (m+1)^2 + t5 (m+1) qt + t6 qt^2 ; qt(-1)=P0-E=B ; at m=-p: (m+1)=-B/E
    t6n=ev(R,-one);t4n=R[2]*P0*P0-R[1]*P0*E+R[0]*E*E   # E^2 R(-p) ; t4=E^2R(-p)/B^2
    t5n=(R[2]*F['B']**2-t4n-t6n*E*E);q,r=divmod(t5n,E);assert r==0
    for n in (t4n,q,t6n):
        d2=dict(den);d2['B']=2;sn,sd=red([n],d2,list(d2));out.append((sn[0],{k:e for k,e in sd.items() if e}))
    return G,out
if __name__=="__main__":
    T=time.time();G,s=solve()
    pickle.dump([(list(zip([tuple(int(x) for x in k) for k in n.monoms()],[int(v) for v in n.coeffs()])),d) for n,d in s],open('chsym.pkl','wb'))
    for i,(n,d) in enumerate(s):print('s%d'%i,len(n.coeffs()),'terms deg',n.total_degree(),'den',d)
    print(time.time()-T)
