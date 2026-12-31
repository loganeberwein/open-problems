import ta9,itertools,pickle,sys
from multiprocessing import Pool
def lists(r):
    J=[]
    for c in ('star','WV'):
        for t in itertools.product('VWB',repeat=4):
            if t[2]>t[3]: continue
            HB=tuple(x for x,q in zip((2,3,4,5),t) if q=='B')
            if max(t.count('V'),t.count('W'))>r: continue
            for E,l in ta9.structures(HB):
                n=sum(l.values())+len(HB)
                for s in range(0,2*r+2-n):
                    if (2*r+1-n-s)%2==0: J.append((c,''.join(t),E,l,s))
    return J
if __name__=="__main__":
    ta9.SMAX=99                      # s is exact here
    R=[]
    for r in (4,3):
        J=lists(r)
        with Pool(2) as P: O=P.map(ta9.one,J,chunksize=20)
        K=[('B',r,t[1],t[2],tuple(t[3].values()),t[4],t[0]=='WV') for t,v in O if v is not None and v>=r];print(r,len(J),'allowed',len(K),flush=True);R+=K
    pickle.dump(R,open('r34a2.pkl','wb'))
