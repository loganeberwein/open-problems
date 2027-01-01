import json,random,runb1
from multiprocessing import Pool
from collections import Counter
L=[json.loads(l) for l in open('../v8/b1_m6.jsonl')];R=random.Random(6)
b=lambda x:x[0][2].count(4)>=3
P=[x for x in L if x[2][0]['perm'] is not None];S=R.sample(P,25)+R.sample([x for x in L if b(x)],80)+R.sample(L,95)
def j(x):
    t=(x[0][0],x[0][1],tuple(x[0][2]),tuple((tuple(a),k) for a,k in x[1]));return x,runb1.one(t)[1]
if __name__=='__main__':
    c=Counter()
    with Pool(2) as Q:
        for x,o in Q.imap_unordered(j,S):
            ok=all(a!='nofit' and a.get('ok') for a in o);c['certified' if ok else 'OPEN']+=1;c['certificates']+=len(o);c['same hashes']+=[a.get('sha') for a in o]==[a['sha'] for a in x[2]];c['beta>=3']+=b(x)
            if not ok: print('OPEN',x[:2],flush=True)
    print(dict(c))
