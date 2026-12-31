import json,sys,itertools
from fractions import Fraction as F
G=[json.load(open(f)) for f in('S1.json','S2.json')];eps=[F(e) for e in sys.argv[1:3]]
sym=[]
for r in range(4):
    for m in(0,1):sym.append([((-(z+r))%4 if m else (z+r)%4) for z in range(4)])
def dead(co,s,ins):
    for g,e in zip(G,eps):
        p=[F(x,g['W'])+e for x in g['prices']]
        for t in sym:
            if co*p[0]+sum(s[t[z]]*p[1+z] for z in range(4))+ins*p[5]<F(*g['total']):return True
    return False
for tot,ins in((9,6),(8,7)):
    al=[s for s in itertools.product(range(tot+1),repeat=4) if sum(s)==tot];lf=[s for s in al if not dead(4,s,ins)]
    print((4,0,tot,ins),'side distributions (left,bottom,right,top) not excluded up to symmetry:',sorted({max(tuple(s[t[z]] for z in range(4)) for t in sym) for s in lf}))
