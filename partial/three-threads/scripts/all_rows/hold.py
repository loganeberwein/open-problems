from fib3 import *
def pts(l,t):
    a,_,b=l;ref=tuple(x-2 for x in l);H=poly(l,ref)
    def up(p,L):
        for x,y in zip(L,ref):p=pm(p,fac(range(y+1,x+1)))
        return p
    A=(a,a-1,b);Bs=(a,a,b-1);h=[poly(A,ref)]
    names=["H'",'B','p0','-p2','-W0','W3'];V=[[-x for x in pm([Q(0),Q(1)],H)],poly(Bs,ref),up(fac([a+1,a+1,a+2]),l),[-x for x in up(fac([a+1,1,2]),l)]]
    bb=betas(l);V+=[[-x for x in up(bb[0],l)],up(bb[3],l)]
    q=quo(h+V,H,ref,t);return [(names[i],names[j]) for i,j in cone(q[0],q[1:])]
R=collections.Counter()
for l in [(12,12,5),(20,20,4),(9,9,8),(15,15,10),(10,10,6),(30,30,8)]:
    print(l,[ (float(t),pts(l,t)) for t in TS])
