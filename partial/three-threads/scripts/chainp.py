# exact coefficients of the 7-chain with interior point p; integers via common scaling
from fractions import Fraction as Q
from pat import Gnum
import itertools,collections,sys,random
def horner(g,x):
    r=Q(0)
    for c in reversed(g):r=r*x+c
    return r
def divlin(g,a): # divide by (m+a) exact
    o=[Q(0)]*(len(g)-1);r=Q(0)
    for k in range(len(g)-1,0,-1):
        r=g[k]-a*r if k==len(g)-1 and False else g[k]-a*(o[k] if k<len(o) else 0);o[k-1]=r
    assert g[0]-a*o[0]==0;return o
def mul(*f):
    p=[Q(1)]
    for a in f:p=[(p[i-1] if i else 0)+(a*p[i] if i<len(p) else 0) for i in range(len(p)+1)]
    return p
def sub(a,b,c):
    n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)-c*(b[i] if i<len(b) else 0) for i in range(n)]
def trim(g,n): 
    assert all(x==0 for x in g[n:]);return g[:n]
def coef(l,p):
    G=[Q(v) for v in Gnum(l)];G+= [Q(0)]*(7-len(G));L1,L2,L3,L4=[x+1 for x in l];p=Q(p);ev=lambda f,x:horner(mul(*f),x)
    f=[1,1,2,3,p,p];s0=horner(G,-L1)/ev(f,-L1);R=divlin(sub(G,mul(*f),s0),L1)
    f=[1,1,2,3,p];s1=horner(R,-L2)/ev(f,-L2);R=divlin(sub(R,mul(*f),s1),L2)
    f=[1,1,2,3];s2=horner(R,-L3)/ev(f,-L3);R=divlin(sub(R,mul(*f),s2),L3)
    f=[1,1,2];s3=horner(R,-L4)/ev(f,-L4);R=divlin(sub(R,mul(*f),s3),L4)
    # R quadratic = s4 (m+1)^2+s5(m+1)(m+p)+s6(m+p)^2
    s6=horner(R,-1)/(p-1)**2;s4=horner(R,-p)/(1-p)**2;s5=R[2]-s4-s6
    return [s0,s1,s2,s3,s4,s5,s6]
if __name__=="__main__":
    M=int(sys.argv[1]);C=collections.Counter();bad=collections.defaultdict(list);n=0
    for l in itertools.product(range(M,2,-1),repeat=4):
        if not(l[0]>=l[1]>=l[2]>=l[3] and l[0]>l[3]):continue
        n+=1;p=2+Q(4*l[3],l[0]-l[3]+4)
        if p>=l[1]+1:bad['p>=L2'].append((l,()));continue
        s=coef(l,p);neg=tuple(i for i,v in enumerate(s) if v<0)
        if neg:
            t=''.join('=' if l[i]==l[i+1] else '>' for i in range(3));bad[t].append((l,neg))
    print(n,{k:len(v) for k,v in bad.items()})
    for k,v in bad.items():print(k,collections.Counter(x[1] for x in v),v[:10] if len(v)>40 else v)
