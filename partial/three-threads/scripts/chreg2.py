from chreg import *
zero=c.constant(0)
def rep(nm,L,idx=range(7),q=True):
    out=[(i,)+neg(L,i)[:2]+((neg(L,i)[2][:3],)) for i in idx if neg(L,i)[0]]
    if q:
        l1,l2,l3,l4=L;Q2=(l1-l4+4)*(l2+1)-(2*l1+2*l4+8);b=[v for v in Q2.coeffs() if v<0]
        if b or Q2==0 or min(int(v) for v in Q2.coeffs())<=0:out.append(('Q2',str(Q2)))
        elif tuple([0]*4) not in [tuple(int(a) for a in k) for k in Q2.monoms()]:out.append(('Q2 no const',))
    print(nm,'OK' if not out else out)
def g(g1,g2,g3,w):l4=w;l3=l4+g3;l2=l3+g2;return (l2+g1,l2,l3,l4)
rep('=>>',g(zero,Y+1,Z+1,W+3));rep('>=>',g(X+1,zero,Z+1,W+3));rep('>>=',g(X+1,Y+1,zero,W+3))
rep('=>= g=2 l4>=5',g(zero,zero+2,zero,W+5));rep('=>= g>=3',g(zero,Y+3,zero,W+3))
rep('>== g=3 l4>=5',g(zero+3,zero,zero,W+5));rep('>== g=4 l4>=4',g(zero+4,zero,zero,W+4));rep('>== g>=5',g(X+5,zero,zero,W+3))
rep('>>> no s1',g(X+1,Y+1,Z+1,W+3),[0,2,3,4,5,6])
print('s1 splits')
rep('Z>=Y',g(X+1,Y+1,Y+Z+1,W+3),[1],0);rep('Y>=Z',g(X+1,Y+Z+1,Z+1,W+3),[1],0)
rep('X>=W',g(X+W+1,Y+1,Z+1,W+3),[1],0);rep('W>=X',g(X+1,Y+1,Z+1,W+X+3),[1],0)
rep('gz=1',g(X+1,Y+1,zero+1,W+3),[1],0);rep('gz>=2',g(X+1,Y+1,Z+2,W+3),[1],0);rep('gz>=3',g(X+1,Y+1,Z+3,W+3),[1],0)
rep('w=3',g(X+1,Y+1,Z+1,zero+3),[1],0);rep('w>=4',g(X+1,Y+1,Z+1,W+4),[1],0);rep('w>=5',g(X+1,Y+1,Z+1,W+5),[1],0)
print('s1 with g1<=2*l4')
rep('g1-1<=2(l4-3)',g(2*X+1,Y+1,Z+1,W+X+3),[1],0)
for t in range(1,6):rep('g1=2*l4-5+%d'%t,g(2*W+1+t,Y+1,Z+1,W+3),[1],0)
