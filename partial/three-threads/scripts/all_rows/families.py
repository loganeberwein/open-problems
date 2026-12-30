"""which Ferrers posets are series-parallel (N-free) or graded; naturally labelled"""
from base import parts
import itertools
def cells(l):return [(i,j) for i in range(len(l)) for j in range(l[i])]
def le(p,q):return p[0]<=q[0] and p[1]<=q[1]
def nfree(l):
    C=cells(l);lt=lambda p,q:p!=q and le(p,q);inc=lambda p,q:not le(p,q) and not le(q,p)
    for b in C:                      # N: a<b, c<b, c<d , a||c, a||d, b||d
        dn=[x for x in C if lt(x,b)]
        for a,c in itertools.permutations(dn,2):
            if inc(a,c) and any(lt(c,d) and inc(a,d) and inc(b,d) for d in C):return False
    return True
SP=[];G={}
for n in range(1,15):
    for k in range(1,n+1):
        for l in parts(n,k):
            if nfree(l):SP.append(l)
            h={l[i]+i for i in range(k) if i==k-1 or l[i]>l[i+1]};G.setdefault(n,[0,0]);G[n][1]+=1;G[n][0]+=len(h)==1
hook=lambda l:all(x==1 for x in l[1:])
print('series-parallel, not a hook, n<=14:',[l for l in SP if not hook(l)]);print('all hooks N-free:',all(hook(l) for l in SP) or 'see list');print('graded / all shapes:',G)
