# criterion: f(m)=Omega_lambda(m+1)=base(m)*G(m); base zeros sorted alpha_j<=j; G=sum c_i m^i (m+v)^{e-i}, v=d0+1, c_i>=0
import sys,time
from flint import fmpq_poly,fmpz_mat,fmpq,fmpz_poly
from math import comb,factorial
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def fpoly(l):
    r=len(l);n=sum(l)
    ys=[int(fmpz_mat([[C(l[i]+m,m+i-j) for j in range(r)] for i in range(r)]).det()) for m in range(n+1)]
    # Newton
    c=[];a=ys[:]
    for k in range(n+1): c.append(a[0]);a=[a[i+1]-a[i] for i in range(len(a)-1)]
    p=fmpq_poly([0])
    for k in range(n,-1,-1): p=p*fmpq_poly([-k,1])/(k+1)+c[k] if k<n else fmpq_poly([c[k]])
    return p
def split(p):
    al=[];a=1
    while True:
        # zero at -a?
        hit=False
        while p(-a)==0: p=p//fmpq_poly([a,1]);al.append(a);hit=True
        a+=1
        if a>p.degree()+len(al)+2: break
    al.sort(); 
    assert all(x<=j+1 for j,x in enumerate(al)),al
    return al,p
def coeffs(G,v): # G = sum c_i m^i (m+v)^(e-i): put m = v s/(1-s): m+v=v/(1-s); G*(1-s)^e/v^e
    e=G.degree();out=fmpq_poly([0]);s=fmpq_poly([0,1])
    for i in range(e+1): out+=G[i]*fmpq(v)**i*s**i*fmpq_poly([1,-1])**(e-i)
    return [out[i] for i in range(e+1)]
def parts(n,m=None):
    m=m or n
    if n==0: yield ();return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
if __name__=="__main__":
    print(fpoly((2,1)),fpoly((2,1))(1))
    for n in range(2,int(sys.argv[1])+1):
        t=time.time();tot=bad=0;ex=[];mv=0
        for l in parts(n):
            c=tuple(sum(1 for x in l if x>j) for j in range(l[0]))
            if len(l)>len(c) or (len(l)==len(c) and l<c): continue
            al,G=split(fpoly(l));tot+=1
            if G.degree()>0:
                cc=coeffs(G,len(al)+1)
                if min(cc)<0: bad+=1;ex.append((l,len(al),G.degree()))
        print(n,tot,'fail',bad,ex[:4],round(time.time()-t,1),flush=True)
