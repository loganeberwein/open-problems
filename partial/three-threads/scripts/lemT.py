# extended type T rows: transversals of a partition, weight mu_|S| c^S, mu log-concave of any length. (R),(S),(T): contraction<<deletion
import random,sys,time,itertools
from math import prod
from lem import mul,F,prec,roots,lc,rpart
def trow(cl,c,mu):
    out=[]
    for s in range(min(len(cl),len(mu)-1)+1):
        for T in itertools.combinations(cl,s):
            for S in itertools.product(*T): out.append((frozenset(S),mu[s]*prod(c[i] for i in S)))
    return out
if __name__=="__main__":
    random.seed(int(sys.argv[1]));T=time.time();cnt={}
    def rec(n,r,info):
        cnt[(n,str(r))]=cnt.get((n,str(r)),0)+1
        if r is False: print('VIOLATION',n,info)
    while time.time()-T<float(sys.argv[2]):
        d=random.randint(3,6);n=random.randint(1,5 if d<6 else 4);P={(0,)*d:1}
        rr=lambda:trow(rpart([i for i in range(d) if random.random()<.9] or [0]),[random.randint(1,4) for _ in range(d)],lc(random.randint(2,d+1)))
        for _ in range(n):P=mul(P,rr())
        a=[random.choice([0,0,0,1,2]) for _ in range(d)];f=F(P,a)
        if f:rec('R',roots(f) is not None,(a,))
        i=random.randrange(d);b=a[:];b[i]+=1;rec('S',prec(f,F(P,b)),(a,i))
        cl=rpart(list(range(d)));c=[random.randint(1,4) for _ in range(d)];mu=lc(random.randint(3,d+1));C=cl[0];D=cl[1:]
        rec('T',prec(F(mul(P,trow(D,c,mu[1:])),a),F(mul(P,trow(([C[1:]] if C[1:] else [])+D,c,mu)),a)),(a,cl,c,mu))
    print(cnt)
