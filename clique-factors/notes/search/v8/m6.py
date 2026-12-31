import sys,time,itertools,json
from near import Near
import facts,exp2,cntm
BD6=(8,7,6,5,5)
Near.CARD=True
def build(r,hp,k,w=('21','22'),order='S9'):
    N=Near(r,6,4,hp,BD6,order=order)
    if not N.ok: return None
    t=time.time();n=N.prepare(k);N.cl+=facts.facts3(N,w);return N
if __name__=="__main__":
    for r,hp in ((4,(1,1,1,0,0)),(6,(1,1,1,0,0)),(6,(1,2,3,0,0)),(7,(1,1,1,0,0))):
        for k,w in ((2,('21',)),(2,('21','22'))):
            t=time.time();N=build(r,hp,k,w);print(r,hp,k,w,'cl',len(N.cl),'gen',round(time.time()-t,1),exp2.meas(N,120,'m6'),flush=True)
