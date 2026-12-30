"""lambda=(a,mu), mu inside 4 rows x 3 columns, all a: Hermite criterion. N has coefficients polynomial in a; it has only real, distinct zeros iff
all leading principal minors of the Hankel matrix of power sums are positive. Each minor (times a positive power of the leading coefficient) is a polynomial in a, checked by exact root counting."""
import itertools,sys
from math import comb
from flint import fmpq_poly,fmpq,fmpz_poly,fmpq_mat
from sturm5 import realrooted
A=fmpq_poly([0,1])
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def binA(m,k): # C(a+m,k) as polynomial in a
    if k<0:return fmpq_poly([0])
    r=fmpq_poly([1])
    for i in range(k):r=r*(A+m-i)/(i+1)
    return r
def det(M):
    if len(M)==1:return M[0][0]
    return sum(((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M))),fmpq_poly([0]))
def Npoly(mu,top):
    """N_0..N_top as polynomials in a. C(a+m,m+1-j)=... entry (1,j): C(l1+m, m+1-j)"""
    n1=sum(mu)+1  # n+1 = a + n1
    W=[]
    for m in range(top+1):
        M=[[binA(m,m-j) for j in range(5)]]+[[fmpq_poly([C(mu[i]+m,m+i+1-j)]) for j in range(5)] for i in range(4)];W.append(det(M))
    N=[]
    for k in range(top+1):
        s=fmpq_poly([0])
        for i in range(k+1):s+=(-1)**i*binA(n1,i)*W[k-i]
        N.append(s)
    return N
def positive_from(p,a0):
    """p(a)>0 for all real a>=a0 : p(a0+x) has positive value at 0, positive leading coeff and no positive real root (Sturm through sympy/flint root isolation)"""
    q=p(A+a0);c=q.coeffs()
    if not c or c[-1]<=0 or c[0]<=0:return False
    if all(x>=0 for x in c):return True
    z=fmpz_poly([int(x) for x in (q*q.denom()).coeffs()])
    for r,_ in z.complex_roots():
        if r.imag.contains(0) and not (r.real<0):return False
    return True
def cert(mu,a0=8):
    d=sum(mu);N=Npoly(mu,d+2)
    while N[-1]==0:N.pop()
    deg=len(N)-1
    # power sums of zeros of N(t)=sum N_k t^k : e_i=(-1)^i N_{deg-i}/N_deg ; use scaled p_k*N_deg^k
    L=N[deg];e=[N[deg-i]*(-1)**i*(L**(i-1) if i else fmpq_poly([1])) for i in range(deg+1)]  # e_i*L^i = (-1)^i N_{deg-i} L^{i-1}
    p=[fmpq_poly([deg])]
    for k in range(1,2*deg-1):
        s=fmpq_poly([0])
        for i in range(1,min(k,deg+1)):s+=(-1)**(i-1)*e[i]*p[k-i]
        if k<=deg:s+=(-1)**(k-1)*k*e[k]
        else:s+=(-1)**(deg-1)*e[deg]*p[k-deg] if deg<k and min(k,deg+1)<=deg else 0
        p.append(s)
    # check with a number
    ok=positive_from(L,a0)
    # minors by fraction-free elimination (Bareiss) over Q[a]
    M=[[p[i+j] for j in range(deg)] for i in range(deg)];prev=fmpq_poly([1]);res=[M[0][0]]
    for k in range(deg-1):
        for i in range(k+1,deg):
            for j in range(k+1,deg):M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k];res.append(M[k+1][k+1])
    bad=[k for k,q in enumerate(res) if not positive_from(q,a0)]
    return deg,ok,bad,res,N
if __name__=="__main__":
    a0=8;tot=0
    for mu in itertools.product(range(3,0,-1),repeat=4):
        if any(x<y for x,y in zip(mu,mu[1:])):continue
        deg,ok,bad,res,N=cert(mu,a0)
        # consistency of the minors with an independent value: number of real zeros for one a
        small=all(realrooted((a,)+mu) for a in range(mu[0],a0+3))
        print(mu,'deg N',deg,'leading>0',ok,'bad minors',bad,'Sturm a<=%d'%(a0+2),small,flush=True)
