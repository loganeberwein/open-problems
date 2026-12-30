"""share of all five-row shapes with l1<=B that lie in open cells (exact count). usage: open_share.py file.json B"""
import json,sys
from math import comb
J=json.load(open(sys.argv[1]));B=int(sys.argv[2])
def cnt(L):
    c,*g=L[0]
    if c>B:return 0
    w=[1]+[0]*(B-c)
    for a in g:
        for i in range(a,B-c+1):w[i]+=w[i-a]
    return sum(w)
assert all(all(x>0 for x in L[0][1:]) for L in J['open'])
o=sum(map(cnt,J['open']));t=comb(B+4,5);print('l1<=%d: shapes %d, in open cells %d (%.2f%%)'%(B,t,o,100*o/t))
