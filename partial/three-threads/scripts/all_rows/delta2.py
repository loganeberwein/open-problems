from delta import *
for K in (2,3,4,5,6):
    R=collections.Counter();ex=None
    for b in range(1,12):
        for a in range(max(b+1,K),b+16):
            w=wdec(a,b,K);d=a-b
            if w is None:R['sing',(a,b)]+=1;continue
            w,x=w[:-1],w[-1];t=[Q(comb(K-1,i)*comb(d+1,i+1)) for i in range(K)]
            sg=[(v>0)-(v<0) for v in w];pat=all(not(sg[i]>0 and sg[i+1]<0) for i in range(K-1));last=w[-1]>=0
            cr=all(t[i]*w[i+1]>=t[i+1]*w[i] for i in range(K-1))
            R['x>=0',x>=0]+=1;R['pattern - +',pat]+=1;R['last>=0',last]+=1;R['cross',cr]+=1
            if not(pat and cr) and ex is None:ex=(a,b,[str(v) for v in w],str(x))
    print(K+1,dict(R),ex)
for a,b,K in ((10,6,3),(12,7,4),(11,4,3)):
    w=wdec(a,b,K);print((a,b,K),[str(v) for v in w],'sum',sum(w[:-1]),'x',w[-1], factorial(K)*comb(a-b,K)*Q(prod(range(a+1,a+K+1)),prod(range(a-K+1,a+1))))
