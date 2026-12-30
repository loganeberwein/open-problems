"""Exact proof that 12 closed unit squares cover a square of side 301/100 > 3.  Integers/rationals only."""
from fractions import Fraction as F
import json,sys
d=json.load(open('cover12.json'));L=F(*d['L']);sq=[]
for x,y,t in d['orbit']:                      # centre (x,y), tan(half angle) t; three more squares by quarter turns about 0
    x,y,t=F(*x),F(*y),F(*t);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t);assert c*c+s*s==1
    for a,b in((1,0),(0,1),(-1,0),(0,-1)):sq.append((a*x-b*y,b*x+a*y,c,s))
assert len(sq)==12
def inside(q,X,Y):
    x,y,c,s=q;return abs(c*(X-x)+s*(Y-y))<=F(1,2) and abs(-s*(X-x)+c*(Y-y))<=F(1,2)
# the target [-L/2,L/2]^2 is the union of 4 quarter turns of [0,L/2]^2 and the 12 squares are invariant, so check [0,L/2]^2
st=[(F(0),F(0),L/2)];n=0;small=L
while st:
    x,y,h=st.pop()
    if any(all(inside(q,X,Y) for X in(x,x+h) for Y in(y,y+h)) for q in sq):n+=1;small=min(small,h);continue
    if h<F(1,10**5):sys.exit(f'not covered near {float(x)},{float(y)}')
    h/=2;st+=[(x,y,h),(x+h,y,h),(x,y+h,h),(x+h,y+h,h)]
print('COVERED: side',L,'by 12 unit squares;',n,'boxes, smallest side',float(small))
