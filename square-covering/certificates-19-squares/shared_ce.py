# Second family: A untilted, S1, S2, B tilted clockwise, Q untilted almost on top of A.  Exact rational arithmetic.
from lattice_ce import *
def mir(P,x0): return [(2*x0-x,y) for x,y in reversed(P)]
def config(L,t,p,e,q):
    """t = tan(theta/2); p = height of Q; e = overlap of A and S1 on the side."""
    c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
    A=[(F(0),F(0)),(F(1),F(0)),(F(1),F(1)),(F(0),F(1))]
    # clockwise column: its axis is (s,c); the lowest vertex is the right one, at height -s, the left one is at height 0
    def col(i,j):
        x=1-e+i/c            # left end of the chord on y=0 is the left bottom vertex
        P=[(x,F(0)),(x+c,-s),(x+c+s,-s+c),(x+s,c)]
        return [(a+j*s,b+j*c) for a,b in P]
    Q=[(q+a,p+b) for a,b in [(0,0),(1,0),(1,1),(0,1)]]
    B=col(2,0)
    return A,B,[A]+[col(i,j) for j in range(3) for i in range(3)]+[Q]
def family(t,f=F(1,4)):
    c=(1-t*t)/(1+t*t); T=2*t/(1-t*t); exc=3/c-3        # chords 1 + 3/c - e = L
    L=4+exc*f; e=exc*(1-f); p=e/T; q=T                 # p = height of the lowest point of the wedge
    A,B,Sq=config(L,t,p,e,q)
    return L,p,q,evaluate(L,Sq,A,B,F(2,5))
if __name__=='__main__':
    for den in (10,20,40,55,100,1000):
        L,p,q,(w,unc,re,phi)=family(F(1,den))
        print(f"t=1/{den}  L-4={float(L-4):.3e}  p={float(p):.5f}  waste={w.numerator/w.denominator:.5f}  uncovered area={unc}  reaches={[round(float(x),5) for x in re]}  Phi(0.4)={float(phi):.5f}  Phi(0.8)={float(phi+F(2,5)*(re[0]+re[2]-re[1]-re[3])):.5f}")
