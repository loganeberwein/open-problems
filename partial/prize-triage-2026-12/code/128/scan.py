import sys,subprocess,numpy as np,networkx as nx,time
from multiprocessing import Pool
from core import *
def twinfree(A):
    rows=[tuple(r) for r in A.astype(int)];return len(set(rows))==len(rows)
def work(g6):
    G=nx.from_graph6_bytes(g6.encode());A=nx.to_numpy_array(G);m=len(A)
    if not twinfree(A):return None
    rng=np.random.default_rng(abs(hash(g6))%2**32)
    w0=np.ones(m)/m;u=minhalf(A,w0);best=u;bw=w0
    for t in range(12):  # cheap random screen
        w=rng.dirichlet(np.ones(m)*4);v=minhalf(A,w)
        if v>best:best,bw=v,w
    if best>=0.5*0.02:
        bw,best=optimize(A,bw,iters=40)
    return (best,u,g6,list(bw))
if __name__=='__main__':
    n=int(sys.argv[1]);t=time.time()
    out=subprocess.run(['nauty-geng','-t','-c','-d2','-q',str(n)],capture_output=True,text=True).stdout.split()
    with Pool(2) as p:res=[r for r in p.imap_unordered(work,out,chunksize=20) if r]
    res.sort(reverse=True)
    print(n,'graphs',len(out),'twinfree',len(res),'time',round(time.time()-t))
    for r in res[:5]:print(' best %.8f ratio %.6f uniform %.6f %s'%(r[0],r[0]*50,r[1]*50,r[2]))
    print(' #>=0.999:',sum(1 for r in res if r[0]*50>0.999),' max',res[0][0]*50)
    import json;json.dump(res[:20],open(f'scan{n}.json','w'))
