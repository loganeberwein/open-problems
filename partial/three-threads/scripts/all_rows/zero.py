from fib3 import *
def test0(l,t):
    a,_,b=l;ref=tuple(x-2 for x in l);H=poly(l,ref)
    def up(p):
        for x,y in zip(l,ref):p=pm(p,fac(range(y+1,x+1)))
        return p
    A=poly((a,a-1,b),ref);els={"P":up(fac([a+1,a+1,a+2])),"-R":[-x for x in up(fac([1,2,a+1]))]}
    for x in (0,1):
        for y in (1,2):els['-E%d%d'%(x,y)]=[-z for z in up(fac([x,y,a+1]))]
    # upper side: delta <= beta2+1 : M u {2,3,c+2}.. raise of P (none) 
    n=list(els);q=quo([A]+[els[k] for k in n],H,ref,t);return [(n[i],n[j]) for i,j in cone(q[0],q[1:])]
if __name__=="__main__":
    for l in [(9,9,8),(9,9,7),(12,12,8),(12,12,5),(20,20,18),(7,7,4),(14,14,13)]:
        a,_,b=l;s=a-b;t0=Q(4,a*s*(s-1)) if s>1 else Q(100)
        print(l,float(t0),[ (f,test0(l,-t0*Q(f))) for f in ('1/1000','1/10','1/2','9/10','2','100')])
