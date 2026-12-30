"""shapes, cells, equality types and splits for five rows; determinant G (Gnum)"""
import itertools,random,numpy as np
from fractions import Fraction as Q
from functools import lru_cache
from fractions import Fraction as Q
import numpy as np
def Gnum(l):
    # polynomial det as list low->high, r=len(l)
    r=len(l)
    def mul(a,b):
        o=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): o[i+j]+=u*v
        return o
    def add(a,b,s=1):
        n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
    E=[[None]*r for _ in range(r)]
    for i in range(r):
        for j in range(r):
            p=[1]
            for t in range(1,j+1): p=mul(p,[i+1-t,1])
            c=1
            for q in range(j+2,r+1): c*=l[i]-(i+1)+q
            E[i][j]=[c*v for v in p]
    from functools import lru_cache
    @lru_cache(None)
    def det(i,cols):
        if i==r: return (1,)
        s=[0]
        for k,j in enumerate(cols): s=add(s,mul(E[i][j],list(det(i+1,cols[:k]+cols[k+1:]))),(-1)**k)
        return tuple(s)
    p=list(det(0,tuple(range(r))))
    while p[-1]==0:p.pop()
    return p
def poly(g):
    p=[Q(1)]
    for a in g: p=[ (p[i-1] if i else 0)+(a*p[i] if i<len(p) else 0) for i in range(len(p)+1)]
    return p
def solve(A,b):
    n=len(b);M=[r[:]+[v] for r,v in zip(A,b)]
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]!=0),None)
        if p is None:return None
        M[c],M[p]=M[p],M[c];iv=1/M[c][c];M[c]=[v*iv for v in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:f=M[i][c];M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return [r[-1] for r in M]

def blocks(p): # sizes
    b=[1]
    for c in p:
        if c=='=':b[-1]+=1
        else:b.append(1)
    return b
RS=random.Random(1)
def points(L,n=120):
    k=len(L[0])-1;S=set()
    if k==0:return [tuple(t[0] for t in L)]
    for v in itertools.product((0,1),repeat=k):S.add(v)
    if k<=2:
        for v in itertools.product((0,1,2,3,4,6,9,14,25,50,120,500) if k==2 else tuple(range(20))+(25,30,40,60,100,200,600),repeat=k):S.add(v)
    for _ in range(3*n):
        if len(S)>=n+2**k:break
        S.add(tuple(RS.choice([0,0,1,2,3,5,8,13,30,80,300]) for _ in range(k)))
    S=list(S);RS.shuffle(S);return [tuple(t[0]+sum(c*x for c,x in zip(t[1:],v)) for t in L) for v in S]
def splits(L):
    k=len(L[0])-1;out=[]
    def sub(M): # M: list of new expression rows for each old var: (const,new coeffs)
        r=[];kk=len(M[0])-1
        for t in L:
            v=[t[0]]+[0]*kk
            for c,row in zip(t[1:],M):
                for z in range(kk+1):v[z]+=c*row[z]
            r.append(tuple(v))
        return r
    I=lambda j:tuple([0]+[int(z==j) for z in range(k)])
    for j in range(k):
        A=[]
        for i in range(k):
            if i==j:A.append(tuple([0]*k))
            else:A.append(tuple([0]+[int(z==(i if i<j else i-1)) for z in range(k-1)]))
        B=[I(i) for i in range(k)];B[j]=tuple([1]+list(I(j)[1:]));out.append((('0',j),[sub(A),sub(B)]))
    for i,j in itertools.combinations(range(k),2):
        A=[I(z) for z in range(k)];A[i]=tuple(a+b for a,b in zip(I(i),I(j)))
        B=[I(z) for z in range(k)];B[j]=tuple([1]+[a+b for a,b in zip(I(i)[1:],I(j)[1:])]);out.append((('<',i,j),[sub(A),sub(B)]))
    return out
class Kind:
    def __init__(k,p,tail,lo=4):
        k.p=p;k.tail=tuple(tail);k.R=len(p)+1;k.lo=lo
        k.phi=[];i=0
        for b in blocks(p):
            for s in range(1,b):k.phi+=[(i,s)]*(b-s)
            i+=b
        k.const=[]
        if tail:
            S=[k.shape([3,2,5,4][:p.count('>')],7),k.shape([1,4,2,3][:p.count('>')],11)];gs=[]
            for l in S:
                g=[Q(v) for v in Gnum(l)]
                for f in k.phi:g=dv(g,l[f[0]]+f[1])
                gs.append(g)
            for c in range(1,7):
                while True:
                    n=[dv(g,c) for g in gs]
                    if any(x is None for x in n):break
                    gs=n;k.const.append(c)
            k.n=len(gs[0])-1
        else:k.n=10-len(k.phi)
        k.forced=k.phi+k.const;k.m=k.n-k.R   # mids
        # containment of 1..6
        cnt=[sum(1 for i in range(1,k.R+1) if i<=v)-sum(1 for z,c in enumerate(k.tail) if c<v<z+k.R+1)+sum(1 for z,c in enumerate(k.tail) if z+k.R+1<=v<=c)+k.const.count(v) for v in range(1,5)]
        k.contain=all(c>=1 for c in cnt)
    def shape(k,g,w):
        l=[w]*k.R;gi=len(g)
        for i in range(k.R-2,-1,-1):
            if k.p[i]=='>':gi-=1;l[i]=l[i+1]+g[gi]
            else:l[i]=l[i+1]
        return tuple(l)+k.tail
    def generic(k):
        m=k.p.count('>');d=m+1;g=[tuple([1]+[int(z==i) for z in range(d)]) for i in range(m)];w=tuple([k.lo]+[int(z==m) for z in range(d)]);L=[w]*k.R;gi=m
        for i in range(k.R-2,-1,-1):
            if k.p[i]=='>':gi-=1;L[i]=tuple(a+b for a,b in zip(L[i+1],g[gi]))
            else:L[i]=L[i+1]
        return L+[tuple([c]+[0]*d) for c in k.tail]
    def fval(k,l):return [l[f[0]]+f[1] for f in k.phi]+k.const
    def highs(k,l,opt):
        out=[];i=0
        for b,o in zip(blocks(k.p),opt):out+=[l[i]+1+x for x in sorted(o,reverse=True)];i+=b
        return out
    def opts(k):
        r=[]
        for b in blocks(k.p):r.append({1:[(0,)],2:[(0,0),(0,1)],3:[(0,0,0),(0,0,1),(0,1,1),(0,1,2)],4:[(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,1,1,1),(0,0,1,2),(0,1,1,2),(0,1,2,2),(0,1,2,3)]}[b])
        return list(itertools.product(*r))
    def eF(k,F):
        a,par,low,opt,ch=F;H=[];i=0
        for b,o in zip(blocks(k.p),opt):H+=[(i,x+1) for x in sorted(o,reverse=True)];i+=b
        return dict(a=a,par=par if any(c[1]!='0' or c[2]!='0' for c in ch) else None,lows=low,highs=H,chain=ch)
def dv(g,a):
    o=[Q(0)]*(len(g)-1)
    for k in range(len(g)-1,0,-1):o[k-1]=g[k]-a*(o[k] if k<len(o) else 0)
    return o if len(g)>1 and g[0]==a*o[0] else None
def sM(l,t): # signed count of M at levels <= t (array)
    t=np.floor(np.array(t)+1e-9);c=np.zeros(len(t))
    for i,x in enumerate(l):c+=np.where(t>=i,np.minimum(x,t)-i,np.where(t>x,x-t,0.))
    return c
