"""exact check of the closed recursions for all row numbers"""
from ratio import *
from base import om
def Hc(d,K):return [Q(comb(K,j)*factorial(K),factorial(j))*prodfall(d,j) for j in range(K+1)]
def prodfall(d,j):
    r=1
    for i in range(j):r*=d-i
    return r
def f(j,b,K,n):
    r=1
    for s in list(range(1,j+1))+list(range(b+j+1,b+K+1)):r*=n+s
    return r
def base(a,b,K,n,c): # common factor: om(l,m)=const*base*(sum h_j f_j) with base = [1,a]*R
    r=Q(1)
    for x in range(1,a+1):r*=n+x
    for i in range(1,K+1):r*=Q(factorial(n+b),factorial(n+i))
    for x in F(b,K):r*=n+x
    return r
def row1(a,b,K):
    """y_j/h_j = (a+K)/d (1-(b-1)w_j); plus -c t at j=0"""
    d=a-b;J=min(K,d);w=[Q(1,a-1)]
    c=Q(a+K)*prodfall(d-1,K)
    for i in range(K):c*=a+i
    for i in range(K+1):c/=a-i if a-i else 1
    h=Hc(d,K)
    for j in range(J):
        v=(1+Q((j+1)**2,K-j)*w[j])
        w.append(v/(a-2-j))
    y=[Q(a+K,d)*(1-(b-1)*x)*h[j] for j,x in enumerate(w)]
    if d>=K:y[K]-=c*(K+1)/(a-1-K)
    return y,c,h
def last(a,b,K):
    d=a-b;J=min(K,d);eps=[None]*(J+1)
    for i in range(J,-1,-1):
        eps[i]=(Q((K-i)*(d-i),i+1)*(eps[i+1] if i<J else 0)+Q((b-1)*(K+1),i+1))/(b+i-1)
    return eps
if __name__=="__main__":
    ok=collections.Counter()
    for K in range(2,7):
        for b in range(2,9):
            for a in range(b+1,b+10):
                if a+K*b>60:continue
                d=a-b;l=(a,)+(b,)*K;h=Hc(d,K);J=min(K,d)
                k=Q(om(l,1))/(base(a,b,K,1,b)*sum(x*f(j,b,K,1) for j,x in enumerate(h)))
                y,c,_=row1(a,b,K);A=(a-1,)+(b,)*K;r=[u/v for u,v in zip(y,h)];ok['row1 decreasing',all(r[i]>=r[i+1] for i in range(J)) and c>=0]+=1
                good=True
                for m in range(1,sum(l)//1 and 2*K+4):
                    v=k*(base(a,b,K,m,b)*sum(y[j]*f(j,b,K,m) for j in range(J+1)));w=1
                    for x in range(0,K+1):w*=m+x
                    v-=k*c*w*base(a,b,K,m,b)/(m+a);good&=v==om(A,m)
                ok['row1 identity',good]+=1
                e=last(a,b,K);q=Q(d+1,factorial(K)*K);A=l[:-1]+(b-1,);ok['last decreasing',all(e[i]>=e[i+1] for i in range(J))]+=1
                S=lambda n:base(a,b,K,n,b)*sum((e[j]-1)*h[j]*f(j,b,K,n) for j in range(J+1))
                rt={Q(om(l,m)-om(A,m))/S(m-1) for m in range(1,2*K+5)};ok['last identity',len(rt)==1 and min(rt)>0]+=1
                l2=(a,)*K+(b,)
    print(dict(ok))
