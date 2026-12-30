from kab import *
R=collections.Counter()
for l in shapes2(30):
    K,a,b=ab(l)
    if not a or not b: continue
    z=lambda p:roots(p) if len(p)>1 else []
    rK,ra,rb=z(K),z(a),z(b)
    R['a<<K',ilseq(ra,rK)]+=1;R['b<<K',ilseq(rb,rK)]+=1;R['a<<b',ilseq(ra,rb)]+=1;R['b<<a',ilseq(rb,ra)]+=1;R['a<<b or b<<a',ilseq(rb,ra) or ilseq(ra,rb)]+=1
print(R)
