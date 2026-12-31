import sys,pickle,itertools,json,time
from multiprocessing import Pool
from cert import run
from best import placements
def specs(fam):
    P=list(placements(5,4,(2,3)));l5=pickle.load(open('l5.pkl','rb'));l6=pickle.load(open('l6.pkl','rb'))
    if fam=='r234': return [('P',r,a,hp,4 if r==4 else 3) for r in (4,3,2) for a,hp in P]
    if fam=='r5a3': return [('P',5,a,hp,4) for a,hp in P if a==3]
    if fam=='r5a2struct': return [('B',5,tt,E,l,s,4,conf=='WV') for conf,tt,E,l,s,b in l5]
    if fam=='r67a2struct': return [('B',r,tt,E,l,s,4,True) for tt,E,l,s,b in l6 for r in range(6,b+1)]
    if fam=='r67a3': return [('P',6,3,(i,j,0,0),3) for i in (1,2,3) for j in (1,2,3)]+[('P',6,3,(i,0,0,0),3) for i in (1,2,3)]+[('P',7,3,(i,j,0,0),3) for i in (1,2,3) for j in (1,2,3)]
    if fam=='a2struct': return sorted([('B',r,tt,E,l,s_,4,conf=='WV') for conf,tt,E,l,s_,b in pickle.load(open('l9.pkl','rb')) for r in range(5,b+1)],key=lambda t:t[1])
    if fam=='r5a2': return [('P',5,a,hp,4) for a,hp in P if a==2]
if __name__=="__main__":
    for fam in sys.argv[1:]:
        J=specs(fam);T=time.time();c={};f=open(f'cert_{fam}.jsonl','w')
        with Pool(2) as p:
            for x in p.imap_unordered(run,J): c[x[1]]=c.get(x[1],0)+1;f.write(json.dumps(x)+'\n');f.flush()
        print(fam,len(J),c,round(time.time()-T),flush=True)
