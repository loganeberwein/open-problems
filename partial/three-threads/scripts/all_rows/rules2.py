from rules import *
def job2(l):
    g=set(good(l));r=len(corners(l));k=keys(l);o={}
    for nm in ('height','syt','mean'):
        v=k[nm];rk=sorted(range(r),key=lambda i:-v[i])
        # all orders compatible with weakly decreasing v
        o[nm+' some tie']=any(all(v[p[i]]>=v[p[i+1]]-1e-9 for i in range(r-1)) for p in g);o[nm+' all ties']=all(p in g for p in itertools.permutations(range(r)) if all(v[p[i]]>=v[p[i+1]]-1e-9 for i in range(r-1)))
    o['height or syt']=o['height some tie'] or o['syt some tie'];return l,g,o,k
if __name__=="__main__":
    for rr_,N in ((3,24),(4,23),(5,22)):
        J=[l for n in range(6,N+1) for k in range(rr_,n) for l in parts(n,k) if len(corners(l))==rr_];R=collections.Counter();bad=[]
        with Pool(2) as p:
            for l,g,o,k in p.imap_unordered(job2,J,4):
                for a,b in o.items():R[a]+=b
                R['some order']+=bool(g)
                if not o['height some tie']:bad.append((sum(l),l,k['height'],k['syt'] if 0 else '',o['syt some tie'],len(g)))
        bad.sort();print(rr_,'corners, size<=',N,len(J),dict(R));[print('   ',x) for x in bad[:24]];sys.stdout.flush()
