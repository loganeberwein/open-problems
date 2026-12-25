import random,itertools,sys,time
from lem import *
from mat import linear
def mrow(ind,c): 
    from math import prod
    return [(frozenset(S),prod(c[i] for i in S)) for S in ind]
def rk(ind): return max(len(S) for S in ind)
def contr(ind,e): return [S-{e} for S in ind if e in S]
def dele(ind,e): return [S for S in ind if e not in S]
def size(ind,k): return [S for S in ind if len(S)==k]
K4=linear([(1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1)],2)[0]
W3=linear([(1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,0,2)],3)[0] # some ternary rank 3
Q6=linear([(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,2,3),(1,1,0)],5)[0]
random.seed(int(sys.argv[1]));T=time.time();cnt={}
def rec(name,r,info):
    k=(name,str(r));cnt[k]=cnt.get(k,0)+1
    if r is False and cnt[k]<=2: print("VIOLATION",name,info,flush=True)
def rndm(d):
    if d==6 and random.random()<.7: return [set(S) for S in random.choice([K4,K4,W3,Q6])]
    q=random.choice([2,3]);r=random.choice([3,3,4]);
    while True:
        v=[tuple(random.randrange(q) for _ in range(r)) for _ in range(d)]
        if all(any(x) for x in v): return linear(v,q)[0]
while time.time()-T<float(sys.argv[2]):
    d=random.choice([4,5,5,6,6]); n=random.randint(1,4 if d<6 else 3);P={(0,)*d:1};c1=[random.choice([1,1,1,2,5,20]) for _ in range(d)]
    for _ in range(n): P=mul(P,rrow(d) if random.random()<.5 else mrow(rndm(d),c1))
    a=[random.choice([0,0,0,1,2]) for _ in range(d)];i=random.randrange(d);b=a[:];b[i]+=1
    f=F(P,a)
    if f: rec('real',roots(f) is not None,(a,f))
    rec('shift',prec(f,F(P,b)),(a,i))
    M=rndm(d);c=[random.choice([1,1,2,5,30]) for _ in range(d)];e=random.randrange(d)
    rec('contr<del',prec(F(mul(P,mrow(contr(M,e),c)),a),F(mul(P,mrow(dele(M,e),c)),a)),(d,n,a,M if d<5 else len(M),c,e))
    r=rk(M)
    for k in range(1,r):
        rec('trunc%d'%k,prec(F(mul(P,mrow(size(M,k),c)),a),F(mul(P,mrow(size(M,k+1),c)),a)),(d,n,a,len(M),c,k))
print(cnt)
