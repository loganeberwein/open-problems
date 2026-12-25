import sys,random,time
from nd import *
def fskew(l,mu):
    r=len(l);n=sum(l)-sum(mu)
    ys=[int(fmpz_mat([[C(l[i]-mu[j]+m,m+i-j) for j in range(r)] for i in range(r)]).det()) for m in range(n+1)]
    c=[];a=ys[:]
    for k in range(n+1): c.append(a[0]);a=[a[i+1]-a[i] for i in range(len(a)-1)]
    p=fmpq_poly([c[n]])
    for k in range(n-1,-1,-1): p=p*fmpq_poly([-k,1])/(k+1)+c[k]
    return p
def zin(G,D):  # all zeros in open disk with diameter (-D,0)?
    p=fmpz_poly((G*G.denom()).numer().coeffs()) if False else (G*G.denom()).numer()
    w=0
    for z,m in p.complex_roots():
        a=float(z.real.mid());b=float(z.imag.mid()); w=max(w,(a*a+b*b)/(D*max(-a,1e-9)) if a<0 else 9)
    return w
if __name__=="__main__":
    for l,mu in [((51,44),(6,0)),((47,44),(6,0)),((20,20),(1,0)),((9,8),(3,0)),((5,4,3),(2,1,0))]:
        al,G=split(fskew(l,mu)); cc=coeffs(G,len(al)+1); print('skew',l,mu,'deg G',G.degree(),'neg coeffs',sum(c<0 for c in cc),'disk ratio',round(zin(G,len(al)+1),3))
    random.seed(5);t=time.time();cnt=0;bad=0;worst=[]
    while time.time()-t<150:
        r=random.randint(3,9);M=random.choice([6,12,25,60]);l=tuple(sorted((random.randint(1,M) for _ in range(r)),reverse=True))
        if random.random()<.3: l=(random.choice([100,200]),)+l
        if sum(l)>330: continue
        c=tuple(sum(1 for x in l if x>j) for j in range(l[0]))
        if len(c)<len(l): l=c
        al,G=split(fpoly(l));cnt+=1
        if G.degree()>0:
            cc=coeffs(G,len(al)+1)
            if min(cc)<0: bad+=1;print('FAIL',l)
            worst.append((zin(G,len(al)+1),l,G.degree()))
    worst.sort(reverse=True);print(cnt,'random shapes, fails',bad,[(round(a,3),b,c) for a,b,c in worst[:6]])
