"""checks certificates of the window family on actual finite shapes l_i=l+d_i, with no use of the limit polynomial:
 extras = first i of (1,1,2,..,k-1), x_j copies of node_j*l, h elements L_h,...,L_1. For l in a list: solve the coefficients exactly from
 Omega(binomial determinant)/f_M at n+1 points, test one more point, signs, box condition and range. Reports the smallest l in the list that works."""
import json,sys
from fractions import Fraction as Q
from collections import Counter
from math import comb,prod
from flint import fmpq,fmpq_mat,fmpz_mat
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def test(k,z,l0):
    gp=z['gaps'];l=[l0+sum(gp[i:]) for i in range(k)];n=k*(k-1)//2;nd=[Q(x) for x in z['nodes']]
    low=[1]+list(range(1,k));T=[]
    for t in z['terms']:
        i,h=t[0],t[-1];T.append([Q(x) for x in low[:i]]+[nd[j+1]*l0 for j,e in enumerate(t[1:-1]) for _ in range(e)]+[Q(l[s]+1) for s in range(h)])
    assert all(len(t)==n for t in T) and len(T)==n+1
    f=lambda x:fmpq(x.numerator,x.denominator)
    def pr(S,m):
        v=Q(1)
        for b in S:v*=m+b
        return v
    def W(m):   # Omega(m+1)/f_M(m); for l0>1280 the determinant G of the paper, which is proportional
        if l0>1280:
            return Q(int(fmpz_mat([[prod(m+a+1-s for s in range(1,b))*prod(l[a]-a-1+s for s in range(b+1,k+1)) for b in range(1,k+1)] for a in range(k)]).det()))
        o=Q(int(fmpz_mat([[C(l[i]+m,m+i-j) for j in range(k)] for i in range(k)]).det()));d=1
        for i in range(k):
            for v in range(i+1,l[i]+1):d*=m+v
        return o/d
    s=max(1,l0//(n));ms=[1+s*i for i in range(n+2)];y=[W(m) for m in ms]
    A=fmpq_mat(n+1,n+1,[f(pr(t,m)) for m in ms[:-1] for t in T]);b=fmpq_mat(n+1,1,[f(v) for v in y[:-1]])
    try:x=A.solve(b)
    except ZeroDivisionError:return 'singular'
    if min(x[i,0] for i in range(n+1))<0:return 'sign'
    if sum((x[i,0]*f(pr(t,ms[-1])) for i,t in enumerate(T)),fmpq(0))!=f(y[-1]):return 'identity'
    # box: beta0 has all window maxima
    M=Counter(Q(v) for i in range(k) for v in range(i+1,l[i]+1));w=z['window'];cum=[a+k for a in w[1:]];b0=[Q(v) for v in low];p=k
    for j,c in enumerate(cum):b0+=[nd[j+1]*l0]*(c-p);p=c
    if len(b0)!=n:return 'base'
    srt=lambda S:sorted((M+Counter(S)).elements());B0=srt(b0)
    for t in T:
        B=srt(t);S=set(B)
        if any(not u<=v<=u+1 for u,v in zip(B0,B)):return 'box'
        if B[0]<1 or B[-1]>l[0]+1 or any(v not in S for v in range(1,l[0]+1)):return 'range'
    return 'ok'
if __name__=="__main__":
    J=json.load(open(sys.argv[1]));k=J['k'];Ls=[40,160,640,2560,10240,163840];res=Counter();ex=[]
    for z in J['certs']:
        r=None
        for l0 in Ls:
            r=test(k,z,l0)
            if r=='ok':break
        res[l0 if r=='ok' else r]+=1;ex.append((z['gaps'],l0,r))
    print(k,'rows: certificates',len(J['certs']),'smallest tested l where the finite formula holds:',dict(res));print(ex[:12])
