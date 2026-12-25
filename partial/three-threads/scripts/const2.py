# rigorous ball-arithmetic check of all constants in the all-(k,k') theorem for n>=128
from flint import arb,ctx,fmpq
from lcrows import mu,divs
ctx.prec=200
A=lambda a,b=1: arb(a)/arb(b)
def up(x): return x
def lt(name,x,y):
    ok=bool(x<y); print(f"{'ok ' if ok else 'BAD'} {name:62s}{float(x.mid()):.6g} < {float(y.mid()):.6g}"); assert ok
n=128;N=129;pi=arb.pi();e=arb(1).exp()
# ---------- central zeros ----------
# series coefficients of J, then e^J-1
D=60
J=[arb(0)]*(D+1)
def add(i,c):
    if i<=D: J[i]+=c
add(2,A(1,3));add(2,A(1,4));add(4,A(1,5));add(3,A(1,6));add(4,A(1,6));add(5,A(1,6));add(6,A(1,7))
for i in range(4,D+1): add(i,arb(1))
for a in range(0,D+1):            # v^3/(2(1-v)(1-v^3))
    for b in range(0,D//3+1): add(3+a+3*b,A(1,2))
E=[arb(1)]+[arb(0)]*D            # exp via E' = J'E
for m in range(1,D+1): E[m]=sum((j*J[j]*E[m-j] for j in range(1,m+1)),arb(0))/m
Jv=lambda v: v**2/3+v**2/4+v**4/5+(v**3+v**4+v**5)/6+v**6/7+v**4/(1-v)+v**3/(2*(1-v)*(1-v**3))
s0=(A(5,2)/N).sqrt(); rho=pi/s0
lt("rho/n at boundary",rho/n,A(3,17))
kap=[arb(1)]
for l in range(1,9): kap.append(kap[-1]*rho/(n-l+1))
q=A(6,17)
def Tsum(tilt): # 2*sum_l j_l kaphat_l tilt^l ; tail l>D bounded by kaphat_l tilt^l <= kap8 q^-8 *(q tilt)^l and sum_l j_l y^l = e^J(y)-1 at y=2/5>q*tilt
    k=lambda l: (kap[l] if l<=8 else kap[8]*q**(l-8))*tilt**l
    s=sum((E[l]*k(l) for l in range(2,D+1)),arb(0))
    y=A(2,5); assert q*tilt<y
    tail=kap[8]*q**(-8)*(q*tilt/y)**D*(Jv(y).exp()-1)
    return 2*(s+tail)
T=Tsum(arb(1));Ts=Tsum((A(10,179)).exp()); print("T",T,"T*",Ts)
# check kaphat dominates (6/25)^l route for the h_n term and the tails
tailsmall=2*(n+1)*8*A(36,100)**(n//2)                                  # weight 2n on h_n, l<=n/2
tailbig=16*(n+1)*A(18,25)**(n//2)*(1+A(N+1,10))*2*(A(2*N,5)).sqrt()    # l>n/2
lt("all exponential tails",tailsmall*2+tailbig*2,A(1,1000))
c=A(1,1000)+A(21,20)*T+A(1,1000); d=A(1,1000)+A(21,20)*Ts+A(1,1000)
lt("|cos N theta|",c,A(6,100)); lt("derivative loss",d,A(7,100))
low=(1-A(6,100)**2).sqrt()-A(7,100); lt("0.92",A(92,100),low)
lt("CENTRAL: |G| < (p'/p)|S'|",2*A(21,20)*T+A(1,1000),A(92,100)*s0)
# pole sums (as in the consecutive paper)
def pole(e1,M): # sum_{l>=3 odd} 1.5 l (1+c(l^2-1)/M)^-M with explicit tail
    s=arb(0)
    for l in range(3,4001,2): s+=A(3*l,2)*(1+e1*(l*l-1)/M)**(-M)
    return s+arb(4000)**(-30)   # l>4000: each term <= 1.5 l (M/(e1(l^2-1)))^M <= 1.5 l (60/l^2)^32, whose sum is far below 4000^-30
print("pole N/2:",pole(A(5,8)*1,arb(32)) , "pole N:",pole(A(5,4),arb(64)))
# ---------- outer zeros : ratios r_q ----------
def neck(j,q): return sum(mu(d)*q**(j//d) for d in divs(j))//j
def Lq(q,w=arb(1),imin=3,I=400):
    s=arb(0)
    for i in range(imin,I):
        s+=(w/q)**i/i*sum(sum(q**d for d in divs(j)) for j in divs(i) if j<i)
    # tail: inner double sum <= 4 q^{i/2}
    r=w/arb(q).sqrt(); return s+4*r**I/(I*(1-r))
Q=40
lo=[None]*(Q+1);hi=[None]*(Q+1)
wt=A(3,2)
for q_ in range(2,Q+1):
    L,H=arb(10),arb(0)
    for k in range(3,13):
        for ep in (1,-1):
            h=arb(1);maj=arb(1)
            for j in range(1,k):
                m=neck(j,ep*q_) if ep==1 else (sum(mu(d)*(-q_)**(j//d) for d in divs(j)))//j
                h*=(1-(A(ep,q_))**j)**m; maj*=(1-(wt/q_)**j)**(-abs(m))
            tail=maj*wt**(-128)*3
            P=sum((A(1,j) for j in range(1,k)),arb(0)); pl=(-P).exp(); pt=(sum((wt**j/j for j in range(1,k)),arb(0))).exp()*wt**(-128)*3
            a=(h-tail)/(pl+pt);b=(h+tail)/(pl-pt); L=min(L,a,key=lambda t:float(t.lower())) if L>a or True else L; H=max(H,b,key=lambda t:float(t.upper()))
    L13=Lq(q_,imin=13); dl=2*(L13.exp()-1)+2*n*A(4,5)**n*(Lq(q_,A(5,4)).exp()-1)
    lo[q_]=min(L,1-dl,key=lambda t:float(t.lower())); hi[q_]=max(H,1+dl,key=lambda t:float(t.upper()))
eta=[None,None]+[hi[j]/lo[j]-1 for j in range(2,Q+1)]; ee=[None,None]+[j*eta[j] for j in range(2,Q+1)]
print("q, lo, hi, e_q=q*eta_q:",[(j,round(float(lo[j].mid()),4),round(float(hi[j].mid()),4),round(float(ee[j].mid()),4)) for j in range(2,14)])
assert all(ee[j+1]<ee[j] for j in range(2,Q))
# q>Q: |r-1| <= 2(e^{L_q}-1)+2n(4/5)^n e^{L_q(5/4)}, q^2 L_q decreasing -> e_q <= e bound at Q
bd=2*((Lq(Q)).exp()-1)+2*n*A(4,5)**n*(Lq(Q,A(5,4)).exp()-1); lt("e_q for q>=40",Q*((1+bd)/(1-bd)-1),A(7,100))
c0=max(hi[2:],key=lambda t:float(t.upper()))/min(lo[2:],key=lambda t:float(t.lower())); lt("c0 = sup r/r",c0,A(121,100)); c0=A(121,100)
# location of M: at mu=0.57
mu_=A(57,100); rt=arb(128).sqrt()
lt("location: rhs at M=0.57 sqrt n",rt/mu_+mu_*rt/(2*mu_**2*(mu_*rt-1))+c0.log(),A(79,40)*rt)
S0=lambda c:c/(1-c); S1=lambda c:c/(1-c)**2; Sev=lambda c:c**2/(1-c**2)
def check(M,nn_over):  # nn_over: function z -> lower bound of n/z^2
    rr=lambda i,j: hi[i]/lo[j]
    a=rr(M,M+1)*(-nn_over(M+1)).exp(); b=(rr(M,M-1)*(-nn_over(M-1)).exp()) if M>=3 else arb(0)
    ab=(hi[M+1]*hi[M-1]/lo[M]**2*(-nn_over(M)).exp()) if M>=3 else arb(0)
    K=1+c0*max(Sev(a),Sev(b),key=lambda t:float(t.upper()))
    # X+Y>=1/K, XY<=ab
    disc=(1/K)**2-4*ab; assert disc>0; X=((1/K)+disc.sqrt())/2; Y=ab/X
    e2=ee[2]; eM=ee[M]; eP=ee[M+1]; eL=ee[M-1] if M>=3 else arb(0)
    # case A: m=M
    mA=X*(1-eM-eP)-c0*X*(S0(a)+S1(a)+2*eM*S0(a))-Y*(1+eL+eM)-c0*Y*(S0(b)+S1(b)+2*e2*S0(b))
    coef=(1-eM-eP)-c0*(S0(a)+S1(a)+2*eM*S0(a)); assert coef>0
    # case B: m=M-1 (M>=3)
    mB=None
    if M>=3: mB=1-eL-eM-Y*(2+eP+eL)-c0*Y*(2*S0(a)+S1(a)+2*eL*S0(a))-c0*(S1(b)+2*e2*S0(b))
    print(f"M={M} a={float(a.mid()):.4f} b={float(b.mid()):.4f} AB={float(ab.mid()):.4f} X>={float(X.mid()):.4f} marginA={float(mA.mid()):.4f} marginB={float(mB.mid()) if mB is not None else None}")
    assert mA>0 and (mB is None or mB>0)
for M in range(2,7): check(M,lambda z: A(128,z*z))
# M>=7: n>=(M/0.57)^2
for M in range(7,Q): check(M,lambda z,M=M: (A(M)/A(57,100)/z)**2)
# M>=40: a<=0.054, b<=0.0465, AB<=0.0465, e_q<=0.07 (q>=39), e_2 as above
a,b,ab,ei=A(54,1000),A(465,10000),A(465,10000),A(7,100)
lt("a, M>=40",((1+bd)/(1-bd))*(-(A(40,41)*A(100,57))**2).exp(),a); lt("b, M>=40",((1+bd)/(1-bd))**2*(-(A(100,57))**2).exp(),b); lt("e_39",ee[39],ei)
K=1+c0*max(Sev(a),Sev(b),key=lambda t:float(t.upper()));X=((1/K)+((1/K)**2-4*ab).sqrt())/2;Y=ab/X;e2=ee[2]
mA=X*(1-2*ei)-c0*X*(S0(a)+S1(a)+2*ei*S0(a))-Y*(1+2*ei)-c0*Y*(S0(b)+S1(b)+2*e2*S0(b))
mB=1-2*ei-Y*(2+2*ei)-c0*Y*(2*S0(a)+S1(a)+2*ei*S0(a))-c0*(S1(b)+2*e2*S0(b))
lt("M>=40 margins",A(1,2),min(mA,mB,key=lambda t:float(t.lower()))); print("ALL CONSTANTS VERIFIED")
