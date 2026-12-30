from fib3 import cone,quo
from fib2 import *
TS=[-Q(1,10**6),-Q(1,10**5),-Q(1,10000),-Q(1,1000),-Q(1,200),-Q(1,50),-Q(1,10),-Q(1,3),-Q(1),-Q(3),-Q(10),-Q(50),-Q(1000),-Q(100000)]
def up(p,L,ref):
    for a,b in zip(L,ref):p=pm(p,fac(range(b+1,a+1)))
    return p
def nr(L):
    a,b,_=L;return fac([b+1,b+1,b+2]),fac([b+1,1,2])
def abb1(a,b,t):
    l=(a,b,b);A=(a-1,b,b);ref=tuple(x-2 for x in l);H=poly(l,ref);pA=poly(A,ref);W=betas(A);q0,q2=nr(A)
    els=[H,pm([Q(0),Q(1)],pA),up(W[0],A,ref),[-x for x in up(W[3],A,ref)],up(q2,A,ref),[-x for x in up(q0,A,ref)]];nm=['mA','b0','-b3','q2','-q0']
    if a-2>=b:els.append([-x for x in poly((a-2,b,b),ref)]);nm.append('-K1')
    q=quo(els,pA,ref,t);return [(nm[i],nm[j]) for i,j in cone(q[0],q[1:])]
def abb3A(a,b,t):
    l=(a,b,b);A=(a,b,b-1);ref=tuple(x-2 for x in l);H=poly(l,ref);pA=poly(A,ref);W=betas(A)
    els=[H,pm([Q(0),Q(1)],pA),up(W[0],A,ref),[-x for x in up(W[3],A,ref)]];nm=['mA','b0','-b3']
    q=quo(els,pA,ref,t);return [(nm[i],nm[j]) for i,j in cone(q[0],q[1:])]
def abb3H(a,b,t):
    l=(a,b,b);A=(a,b,b-1);ref=tuple(x-2 for x in l);H=poly(l,ref);W=betas(l);q0,q2=nr(l)
    els=[poly(A,ref),[-x for x in pm([Q(0),Q(1)],H)],poly((a-1,b,b),ref),[-x for x in up(W[0],l,ref)],up(W[3],l,ref),[-x for x in up(q2,l,ref)],up(q0,l,ref)];nm=["H'",'B1','-b0','b3','-q2','q0']
    q=quo(els,H,ref,t);return [(nm[i],nm[j]) for i,j in cone(q[0],q[1:])]
if __name__=="__main__":
    S=[(a,b) for b in range(4,15) for a in range(b+1,40) if a+2*b<=44]
    for f in (abb1,abb3A,abb3H):
        ok=0;al=collections.Counter();bad=[]
        for a,b in S:
            o=[f(a,b,t) for t in TS];ok+=all(o)
            if not all(o):bad.append((a,b,[i for i,x in enumerate(o) if not x]))
            for P_ in set(sum(o,[])):al[P_]+=all(P_ in x for x in o)
        print(f.__name__,len(S),ok,bad[:8],bad[-3:],al.most_common(6),flush=True)
