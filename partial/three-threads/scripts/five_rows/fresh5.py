import sys,os,itertools,pickle,time,traceback
from multiprocessing import Pool
from gen2 import Prover,Kind
D=os.path.dirname(os.path.abspath(__file__))+'/state/'
def job(z):
    p,t,bud=z;f=D+'n_'+p.replace('=','e').replace('>','g')+'_'+''.join(map(str,t))
    try:
        K=Kind(p,t);T=time.time();lib=[];done=[];pts=[];L=[K.generic()]
        if os.path.exists(f+'.pkl'):
            done,op,pts,lib=pickle.load(open(f+'.pkl','rb'))
            if not op:return z,'already'
            L=[o[0] for o in op];L.sort(key=lambda l:len(l[0]))
        pr=Prover(K,bud,open(f+'.log','a'),lib=lib)
        for i,l in enumerate(L):pr.b=(time.time()-pr.T)+(bud-(time.time()-pr.T))/(len(L)-i);pr.run([tuple(x) for x in l])
        al=[(fc,F) for fc,l in pr.lib.items() for F in l]
        pickle.dump((done+pr.done,pr.open,pts+pr.pts,al[-60:]),open(f+'.pkl','wb'))
        return z,'cells %d open %d points %d %ds'%(len(done)+len(pr.done),len(pr.open),len(pts)+len(pr.pts),time.time()-T),[o[0] for o in pr.open[:2]]
    except Exception:return z,'ERR '+traceback.format_exc()[-500:]
if __name__=="__main__":
    bud=float(sys.argv[1]);J=[]
    pats=lambda R:[''.join(x) for x in itertools.product('=>',repeat=R-1)]
    for R in (2,3,4,5):J+=[(p,t,bud) for p in pats(R) for t in itertools.combinations_with_replacement((3,2,1),5-R)]
    for rnd in range(int(sys.argv[2])):
        K=[(p,t,bud*1.7**rnd) for p,t,_ in J if not (lambda f:os.path.exists(f) and not pickle.load(open(f,'rb'))[1])(D+'n_'+p.replace('=','e').replace('>','g')+'_'+''.join(map(str,t))+'.pkl')]
        if not K:break
        with Pool(2,maxtasksperchild=1) as P:
            for r in P.imap_unordered(job,K):print(rnd,*r,flush=True)
    print('ALL DONE')
