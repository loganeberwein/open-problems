import pickle,sympy as sp,itertools,time,os,sys
from flint import fmpz_mpoly_ctx,Ordering
l1,l2,l3,l4=sp.symbols('l1 l2 l3 l4')
if not os.path.exists('num4.pkl'):
    s=pickle.load(open('s4g.pkl','rb'));num=[]
    for i,e in enumerate(s):
        n,d=sp.fraction(e)
        if i==0:n=sp.cancel(n/((l1+1)*(l1+2)*(l1+3)*(l1-l2)*(l1-l3)*(l1-l4)))
        num.append([(tuple(k),int(c)) for k,c in sp.Poly(sp.expand(n),l1,l2,l3,l4).terms()])
    pickle.dump(num,open('num4.pkl','wb'))
num=pickle.load(open('num4.pkl','rb'))
ctx=fmpz_mpoly_ctx.get(('x','y','z','w'),Ordering.lex);X,Y,Z,W=ctx.gens();one=ctx.constant(1)
def pw(p,n):
    o=[one]
    for _ in range(n):o.append(o[-1]*p)
    return o
def test(L,stop=True,order=(5,4,3,2,1,0)):
    P=[pw(p,16) for p in L];out={}
    for i in order:
        r=ctx.constant(0)
        for k,c in num[i]:
            r+=c*P[0][k[0]]*P[1][k[1]]*P[2][k[2]]*P[3][k[3]]
        neg=[c for c in r.coeffs() if c<0];out[i]=len(neg)
        if neg and stop:break
    return out
if __name__=="__main__":
    T0=time.time();d=W+3
    for ks in sorted(itertools.product((0,1,2,3),repeat=3),key=sum):
        k1,k2,k3=ks
        if sum(ks)==0 or sum(ks)>4:continue
        c=d+k3*d+X;b=c+k2*d+Y;a=b+k1*d+Z
        print("gaps/l4 (l1-l2,l2-l3,l3-l4) >=",ks,test((a,b,c,d)),round(time.time()-T0),flush=True)
