"""-Q = N_P N_{P+c+d} - N_{P+c} N_{P+d} for arbitrary posets P (natural labels) with new maximal elements c,d above ideals I,J. coefficients >=0 ?"""
import itertools,random,sys,collections
from functools import lru_cache
def eul(n,below):
    """W(t)=sum over linear extensions t^des, natural label = index (below[i] subset of {0..i-1}); transfer over ideals & last element"""
    full=(1<<n)-1;D={}
    st={(1<<i,i):{0:1} for i in range(n) if not below[i]}
    if n==0:return [1]
    for _ in range(n-1):
        new={}
        for (I,l),p in st.items():
            for i in range(n):
                if not I>>i&1 and (below[i]&I)==below[i]:
                    k=(I|1<<i,i);q=new.setdefault(k,{});s=1 if i<l else 0
                    for e,c in p.items():q[e+s]=q.get(e+s,0)+c
        st=new
    r=[0]*n
    for p in st.values():
        for e,c in p.items():r[e]+=c
    while r and r[-1]==0:r.pop()
    return r
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def closed(n,below):
    b=list(below)
    for i in range(n):
        for j in range(i):
            if b[i]>>j&1:b[i]|=b[j]
    return b
def ideals(n,b):return [I for I in range(1<<n) if all(not I>>i&1 or (b[i]&I)==b[i] for i in range(n))]
def minusQ(n,b,I,J):
    K=eul(n,b);A=eul(n+1,b+[I]);B=eul(n+1,b+[J]);H=eul(n+2,b+[I,J]);x=mul(K,H);y=mul(A,B);m=max(len(x),len(y));return [(x[i] if i<len(x) else 0)-(y[i] if i<len(y) else 0) for i in range(m)]
if __name__=="__main__":
    c=collections.Counter()
    for n in range(0,5):
        for bits in itertools.product(*[range(1<<i) for i in range(n)]):
            b=closed(n,bits)
            if tuple(b)!=bits:continue
            for I in ideals(n,b):
                for J in ideals(n,b):
                    if J<I:continue
                    q=minusQ(n,b,I,J);ok=min(q)>=0;c[n,ok]+=1
                    if not ok and c[n,False]<3:print(n,b,bin(I),bin(J),q)
        print(n,dict(c))
    random.seed(1)
    for n in (5,6,7,8,9):
        for _ in range(1500 if n<8 else 300):
            p=random.choice((.1,.25,.4,.6));b=closed(n,[sum((random.random()<p)<<j for j in range(i)) for i in range(n)])
            X=[sum((random.random()<random.choice((.1,.4,.8)))<<j for j in range(n)) for _ in range(2)];X=[x|__import__('functools').reduce(lambda u,v:u|v,[b[i] for i in range(n) if x>>i&1],0) for x in X]
            q=minusQ(n,b,*X);ok=min(q)>=0;c[n,ok]+=1
            if not ok and c[n,False]<3:print(n,b,X,q)
        print(n,c[n,True],c[n,False],flush=True)
