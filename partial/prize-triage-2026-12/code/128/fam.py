import numpy as np,networkx as nx,itertools,sys
from multiprocessing import Pool
from core import *
def andrasfai(k):
    n=3*k-1;G=nx.Graph();G.add_nodes_from(range(n))
    for i in range(n):
        for d in range(1,k+1):
            if (2*d-1)%n and ((2*d-1) % n) : pass
        for d in range(k):
            G.add_edge(i,(i+3*d+1)%n)
    return G
def circ(n,C):
    G=nx.Graph();G.add_nodes_from(range(n))
    for i in range(n):
        for c in C:G.add_edge(i,(i+c)%n)
    return G
def run(item):
    name,G=item;A=nx.to_numpy_array(G);m=len(A)
    assert np.trace(A@A@A)==0,name
    rng=np.random.default_rng(7);best=minhalf(A,np.ones(m)/m);u=best
    for t in range(4):
        w,v=optimize(A,rng.dirichlet(np.ones(m)*4),iters=40);best=max(best,v)
    return name,m,u*50,best*50
if __name__=='__main__':
    items=[('Clebsch16',nx.complement(nx.from_numpy_array(np.array([[1 if bin(i^j).count('1') in(1,4) else 0 for j in range(16)] for i in range(16)]))) if False else nx.from_numpy_array(np.array([[1 if bin(i^j).count('1') in(1,4) else 0 for j in range(16)] for i in range(16)]))),
     ('Groetzsch11',nx.mycielski_graph(4)),('Chvatal12',nx.chvatal_graph()),('Moebius-Kantor16',nx.moebius_kantor_graph()),
     ('Cube4_16',nx.hypercube_graph(4)),('Heawood14',nx.heawood_graph()),('Dodecahedron20',nx.dodecahedral_graph())]
    for k in (3,4,5,6):items.append((f'Andrasfai{3*k-1}',circ(3*k-1,[c for c in range(1,3*k-1) if c%3==1])))
    # sum-free circulants Z_n, n<=17 (connection set symmetric sum-free, maximal ones)
    for n in range(7,18):
        seen=set()
        half=range(1,n//2+1)
        for r in range(1,len(half)+1):
            for H in itertools.combinations(half,r):
                C=set(H)|{(-h)%n for h in H}
                if any(((a+b)%n in C) for a in C for b in C):continue
                key=frozenset(C)
                # canonical under multiplication by units
                from math import gcd
                can=min(tuple(sorted((u*c)%n for c in C)) for u in range(1,n) if gcd(u,n)==1)
                if can in seen:continue
                seen.add(can)
                G=circ(n,sorted(C))
                if nx.is_connected(G):items.append((f'Circ{n}{sorted(C)}',G))
    print(len(items),'graphs',flush=True)
    with Pool(2) as p:res=p.map(run,items,chunksize=1)
    res.sort(key=lambda r:-r[3])
    for r in res[:15]:print('%-40s m=%d uniform %.4f best %.6f'%(r[0],r[1],r[2],r[3]))
