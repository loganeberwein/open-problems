from corner_all import *
def signs(q):
    """is q(x)>=0 for all x<0 ? exact via factorisation and real roots"""
    if q==0:return True
    c,f=q.factor();neg=set()
    # sign changes at negative real zeros of odd multiplicity
    for g,e in f:
        if e%2==0:continue
        for z,_ in g.complex_roots():
            if z.imag==0 and z.real<0:return False
    x=-1
    while q(x)==0:x-=1
    return q(x)>0
if __name__=="__main__":
    R=collections.Counter();
    for n in range(3,int(sys.argv[1])+1):
        for k in range(2,n+1):
            for l in parts(n,k):
                for a,b in itertools.combinations(corners(l),2):
                    A=Np(rem(l,a));B=Np(rem(l,b));m=list(l);m[a]-=1;m[b]-=1;K=Np(tuple(x for x in m if x))
                    q=A*B-K*Np(l);ok=signs(q);R[ok]+=1
                    if n<=8 and n>=6:print(l,a,b,[ (g.coeffs(),e) for g,e in q.factor()[1]],q.factor()[0],ok)
                    if not ok and R[False]<6:print('FAIL',l,a,b,q)
        print(n,dict(R),flush=True)
