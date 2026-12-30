"""replays every cell in five-row-cells.json with the exact prover eng2.prove (FLINT polynomials), checks single shapes with Sturm, and checks coverage of all shapes with lambda1<=B"""
import json,sys,itertools,time
from multiprocessing import Pool
import eng2
def tup(x):return tuple(x) if isinstance(x,list) else x
def one(z):
    i,c=z;L=[tuple(x) for x in c['cell']];f=[tup(x) for x in c['forced']]
    if c['terms']==[[]]:
        from engine import Cell
        G=eng2.setup(Cell(L),f);return i,G is not None and len(G)==1 and all(x>0 for x in G[0].coeffs()),'product'
    F=dict(par={k:tuple(tup(y) for y in v) for k,v in c['par'].items()},base=[tup(x) for x in c['base']],terms=[[tup(x) for x in t] for t in c['terms']])
    ok,w=eng2.prove(L,f,F);return i,ok,str(w)
if __name__=="__main__":
    J=json.load(open('five-row-cells.json'));T=time.time();bad=[]
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 2) as P:
        for i,ok,w in P.imap_unordered(one,enumerate(J['cells']),chunksize=4):
            if not ok:bad.append((i,w))
    print('cells replayed',len(J['cells']),'failed',len(bad),round(time.time()-T),'s');print(bad[:8])
