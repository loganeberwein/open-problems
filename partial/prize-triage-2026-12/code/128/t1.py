import numpy as np,networkx as nx
from core import *
for name,G in [('C5',nx.cycle_graph(5)),('Petersen',nx.petersen_graph())]:
    A=nx.to_numpy_array(G);m=len(A);w=np.ones(m)/m
    print(name,minhalf(A,w),1/50)
    rng=np.random.default_rng(1);best=0
    for t in range(6):
        w0=rng.dirichlet(np.ones(m)*3) if t else w
        w1,v=optimize(A,w0);best=max(best,v)
    print(' best',best,best*50)
