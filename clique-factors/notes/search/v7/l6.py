import ta6,itertools,sys,pickle
from multiprocessing import Pool
def j(t):
    tt,E,leaf,s,thr=t;loc=dict(zip((2,3,4,5),tt));HB=tuple(x for x in loc if loc[x]=='B');st=ta6.status(HB,E,leaf,s)
    if st is None: return t,None
    big=s>=ta6.SMAX-1;return t,ta6.solve(loc,'WV',E,leaf,s,big,st)
if __name__=="__main__":
    J=[]
    for tt in ('WVBW','WVBB','WWBB','WBBV','WBBW','BWBV','WBBB'):
        HB=tuple(x for x,c in zip((2,3,4,5),tt) if c=='B')
        for E,leaf in ta6.structures(HB):
            for s in range(ta6.SMAX+1): J.append((tt,E,leaf,s,6))
    R=[]
    with Pool(2) as P:
        for t,v in P.imap_unordered(j,J,chunksize=8):
            if v and v>=6: R.append((t[0],t[1],tuple(t[2].values()),t[3],v))
    R.sort();pickle.dump(R,open('l6.pkl','wb'))
    for x in R: print(*x)
