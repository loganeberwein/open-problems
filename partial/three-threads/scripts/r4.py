import sys,time,random
from box2 import *
random.seed(int(sys.argv[2]));r=int(sys.argv[1]);t=time.time();st={};bad=[]
while time.time()-t<float(sys.argv[3]):
    M=random.choice([8,10,12]) if r==4 else 7
    l=tuple(sorted((random.randint(3,M) for _ in range(r)),reverse=True))
    al,G=split(fpoly(l))
    q=feasible(al,G,1.0,False,30000); k='yes' if type(q) is tuple else str(q); st[k]=st.get(k,0)+1
    if k!='yes' and k!='big': bad.append((l,k,G.degree()))
print(r,st,sorted(set(bad))[:20])
