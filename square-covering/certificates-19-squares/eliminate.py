import json,sys
from fractions import Fraction as F
G=[json.load(open(f'G{i}.json')) for i in(1,2,3)];eps=[F(e) for e in sys.argv[1:4]];left=[]
for a in range(4,20):
    for b in range(20-a):
        for c in range(20-a-b):
            v=(a,b,c,19-a-b-c)
            if all(sum(n*(F(p,g['W'])+e) for n,p in zip(v,g['prices']))>=F(*g['total']) for g,e in zip(G,eps)):left.append(v)
print('count vectors (corner, two sides, one side, inside) not excluded:',left)
