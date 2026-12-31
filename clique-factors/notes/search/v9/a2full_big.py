import pickle,a2full
from multiprocessing import Pool
def j(x): return x,a2full.Case(*x[:5]).solve(cap=1000,rmin=5)[0]
if __name__=="__main__":
    R=pickle.load(open('l9.pkl','rb'))
    with Pool(2) as P: O=P.map(j,R,chunksize=1)
    print('137 structures, 5<=r<=1000: feasible',sum(b>0 for _,b in O))
