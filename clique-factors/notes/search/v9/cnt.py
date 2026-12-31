import itertools,ta9,ta2
from collections import Counter
def cnt(S,sym=True,confs=2,E0=None):
    n=0
    for t in itertools.product('VWB',repeat=4):
        if sym and t[2]>t[3]: continue
        HB=tuple(x for x,q in zip((2,3,4,5),t) if q=='B')
        n+=sum(1 for E,l in ta9.structures(HB) for s in S if ta9.status(HB,E,l,s) is not None)
    return n
for nm,S in (('0..13',range(14)),('0..14',range(15)),('0..15',range(16)),('0..16',range(17))): print(nm,'x4<=x5:',cnt(S),'both configurations',2*cnt(S))
