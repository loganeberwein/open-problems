from fixb import *
import sys
if __name__=="__main__":
    done={('BWBV',2),('WBBV',1),('WBBV',3),('WBBV',2)}
    J=[(r,)+x[:4]+(4,True,1500.) for x in pickle.load(open('l6.pkl','rb')) for r in range(6,x[4]+1) if (x[0],x[3]) not in done and not (x[0]=='WVBB' and x[3]==1)]
    J.sort(key=lambda t:t[0])
    with Pool(2) as P:
        for t,R,w in P.imap_unordered(job,J): print(t[:5],R[:1] if R[0]!='COUNTEREXAMPLE' else R,R[1:3],w,flush=True)
