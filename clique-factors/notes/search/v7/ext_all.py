import sys,json,certall,ext,time,cert
from multiprocessing import Pool
if __name__=="__main__":
    for fam in ('r234','a2struct','r5a3','r67a3'):
        S=certall.specs(fam);S.sort(key=lambda s:-s[1]);f=open(f'ext_{fam}.jsonl','a')
        done={json.loads(l)['case'] for l in open(f'ext_{fam}.jsonl')};S=[s for s in S if cert.name(s) not in done]
        with Pool(2) as P:
            for x in P.imap_unordered(ext.full,S):
                if x: f.write(json.dumps(x)+'\n');f.flush()
        print(fam,'done',flush=True)
