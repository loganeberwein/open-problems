import pickle,itertools,sys
from flint import fmpz_mpoly_ctx,Ordering
S=pickle.load(open('chsym.pkl','rb'))
c=fmpz_mpoly_ctx.get(('x','y','z','w'),Ordering.lex);X,Y,Z,W=c.gens()
def neg(L,i,full=False):
    n,d=S[i];r=c.constant(0);P=[[c.constant(1)] for _ in L]
    for j,p in enumerate(L):
        for _ in range(20):P[j].append(P[j][-1]*p)
    for k,co in n:r+=co*P[0][k[0]]*P[1][k[1]]*P[2][k[2]]*P[3][k[3]]
    b=[(k,int(v)) for k,v in zip(r.monoms(),r.coeffs()) if v<0]
    return (len(b),len(r.coeffs()),b[:6]) 
def gaps(g1,g2,g3,w=3,vars=(1,1,1)):
    l4=W+w;l3=l4+g3+(Z if vars[2] else 0);l2=l3+g2+(Y if vars[1] else 0);l1=l2+g1+(X if vars[0] else 0);return (l1,l2,l3,l4)
if __name__=="__main__":
    R={'>>>':gaps(1,1,1),'=>>':gaps(0,1,1,vars=(0,1,1)),'>=>':gaps(1,0,1,vars=(1,0,1)),'>>=':gaps(1,1,0,vars=(1,1,0)),'=>= g>=2':gaps(0,2,0,vars=(0,1,0)),'>== g>=3':gaps(3,0,0,vars=(1,0,0))}
    for k,L in R.items():
        print(k);
        for i in range(7):
            n=neg(L,i)
            if n[0]:print('   s%d'%i,n)
