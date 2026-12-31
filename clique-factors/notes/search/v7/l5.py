import ta6,itertools,sys,pickle
from multiprocessing import Pool
def j(t):
    conf,tt,E,leaf,s=t;loc=dict(zip((2,3,4,5),tt));HB=tuple(x for x in loc if loc[x]=='B');st=ta6.status(HB,E,leaf,s)
    if st is None: return t,None
    big=s>=ta6.SMAX-1;return t,ta6.solve(loc,conf,E,leaf,s,big,st)
if __name__=="__main__":
    J=[]
    for conf in ('star','WV'):
      for tt in itertools.product('VWB',repeat=4):
        if ''.join(tt) not in {'star':['VWBB','WVBB'],'WV':['WVWW','WVBV','WVBW','WWBV','WBVV','WBVW','WVBB','WWBB','WBBW','WBBV','BWBV','WBBB']}[conf]: continue
        HB=tuple(x for x,c in zip((2,3,4,5),tt) if c=='B')
        for E,leaf in ta6.structures(HB):
            for s in range(ta6.SMAX+1): J.append((conf,''.join(tt),E,leaf,s))
    import random;random.Random(1).shuffle(J);print(len(J))
    R=[]
    with Pool(2) as P:
        for t,v in P.imap_unordered(j,J,chunksize=8):
            if v and v>=5: R.append((t[0],t[1],t[2],tuple(t[3].values()),t[4],v))
    R.sort();pickle.dump(R,open('l5.pkl','wb'))
    for x in R: print(*x)
