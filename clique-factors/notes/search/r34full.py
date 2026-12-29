import pickle,a2full,json
from multiprocessing import Pool
def j(x):
    _,r,tt,E,lf,s,chain=x;C=a2full.Case('WV' if chain else 'star',tt,E,lf,s);b,w=C.solve(want=r);return x,b
if __name__=="__main__":
    R=pickle.load(open('r34a2.pkl','rb'))
    with Pool(2) as P: O=P.map(j,R,chunksize=2)
    K=[x for x,b in O if b==x[1]];from collections import Counter;print('r=3,4 structures',Counter(x[1] for x in R),'left with full (R4)',Counter(x[1] for x in K))
    pickle.dump(K,open('r34full.pkl','wb'));import cert;H={json.loads(l)['case']:json.loads(l)['hints'] for l in open('../v8/s3_r34a2.jsonl')};print('hints',{r:sum(H[cert.name(x)] for x in K if x[1]==r) for r in (3,4)})
