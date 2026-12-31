import random,json,certall,ext,cert
from multiprocessing import Pool
rng=random.Random(2026)
if __name__=="__main__":
    J=[]
    A=certall.specs('r234');done={json.loads(l)['case'] for l in open('ext_r234.jsonl')}
    J+=rng.sample(certall.specs('r5a3'),25);S=certall.specs('a2struct');J+=rng.sample([s for s in S if s[1]<=7],35);J+=[s for s in S if s[1]==8]
    S=certall.specs('r67a3');J+=[s for s in S if s[1]==6][:2]+[s for s in S if s[1]==7][:2];f=open('ext_smp.jsonl','w')
    with Pool(1) as P:
        for x in P.imap_unordered(ext.full,J):
            if x: f.write(json.dumps(x)+'\n');f.flush()
    print('done')
