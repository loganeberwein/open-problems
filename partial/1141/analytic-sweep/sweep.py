from exact1141 import *
J2 = {0:2,1:3,2:5,3:7,4:11,5:13,6:17,7:20,8:23,9:29,10:33,11:37,12:45,13:50}
def check(N1,N2):
    w=omega_max(N2); c=w-1
    s=lemmaA_s(N2,w); X=max(s*s, X_small(c))
    K=isqrt(N1-1); L2=(2*K+1)//(2*X)
    return L2, J2[c], X, w
import sys
if __name__!="__main__": pass
if __name__=='__main__':
  pass
if __name__=='__main__':
    # find threshold    : scan N upward in steps of 1% from 1e9
    N=10**9
    while True:
        N2=N*101//100
        L2,need,X,w=check(N,N2)
        if L2>=need: 
            print("first ok interval start",N,"L2",L2,"need",need,"X",X,"w",w); break
        N=N2
