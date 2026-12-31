"""Final list for 0 < t <= 1/64: polynomials f(q,t) = sum_k t^k (a_k + b_k q + c_k q^2) <= 0 on q in [q0,q1].  Writes TinyTiltData.lean and tiny_cases.json."""
import sys,json
from math import gcd
sys.argv=['x'];import tiny_tilt_bounds as Z
from tiny_tilt_bounds import Q,P,near,mid,dends,H
T=Q(1,64)
def split(f):
    K=max(k[2] for k in f if f[k]!=0) if any(f.values()) else 0
    assert all(k[1]==0 and k[0]<=2 for k in f if f[k]!=0),[k for k in f if f[k]!=0 and (k[1] or k[0]>2)]
    return [tuple(f.get((i,0,k),Q(0)) for i in range(3)) for k in range(K+1)]
def tri(c,a,b):return (c[0]+c[1]*a+c[2]*a*a,c[0]+c[1]*(a+b)/2+c[2]*a*b,c[0]+c[1]*b+c[2]*b*b)
def ok(L,a,b):
    u=Q(0)
    for c in reversed(L[2:]):u=max(Q(0),*tri(c,a,b))+T*u
    z=tri(L[0],a,b);o=tri(L[1],a,b) if len(L)>1 else (Q(0),)*3
    return all(x<=0 for x in z) and all(x+T*(y+T*u)<=0 for x,y in zip(z,o))
cases=[];polys=[];bad=[]
def j0f(b,pair,box):
    if not pair:return None
    if box[0][1]<=Q(1,2):return set(range(b-3,b+2))
    if box[0][0]>=Q(1,2)+T/2:return set(range(b-2,b+3))
def rec(b,pair,box,dep):
    for n,(nm,fs) in enumerate(near(b,pair,j0f(b,pair,box))):
        L=[split(h) for f in fs for h in dends(f,box,pair)]
        if all(ok(l,*box[0]) for l in L):
            i=len(polys);polys.extend((l,box[0]) for l in L);cases.append(dict(kind='near',b=b,pair=pair,q=[str(x) for x in box[0]],d=[str(x) for x in box[1]],rows=nm,polys=[i,len(polys)]));return
    if dep==0:bad.append((b,pair,box));return
    if pair or box[0][1]-box[0][0]>=box[1][1]-box[1][0]:
        m=(box[0][0]+box[0][1])/2
        if pair and box[0]==(Q(0),Q(1)):m=Q(1,2)+T/2
        A=[[(box[0][0],m),box[1]],[(m,box[0][1]),box[1]]]
    else:m=(box[1][0]+box[1][1])/2;A=[[box[0],(box[1][0],m)],[box[0],(m,box[1][1])]]
    for x in A:rec(b,pair,x,dep-1)
if __name__=='__main__':
    for b in range(-3,H+2):
        for pair in(False,True):
            D=(Q(-1,2),Q(1,2)) if not pair else (Q(0),Q(0));n=len(cases);rec(b,pair,[(Q(0),Q(1)),D],11);k=len(cases)-n
            for nm,f in mid(b,pair):
                L=[split(h) for h in dends(f,[None,D],pair)]
                if not all(ok(l,Q(0),Q(0)) for l in L):bad.append((b,pair,nm))
                i=len(polys);polys.extend((l,(Q(0),Q(0))) for l in L);cases.append(dict(kind='mid',b=b,pair=pair,end=nm,polys=[i,len(polys)]))
            if k>1 or bad:print(b,pair,'near cases',k,'bad',len(bad),flush=True)
    print('cases',len(cases),'polynomials',len(polys),'bad',len(bad),bad[:2])
    seen={};uniq=[]
    out=[]
    for l,(a,b) in polys:
        m=1
        for c in l:
            for x in c:m=m*x.denominator//gcd(m,x.denominator)
        out.append(([tuple(int(x*m) for x in c) for c in l],a,b,m))
    key=lambda o:(str(o[0]),o[1],o[2]);idx=[]
    for o in out:
        if key(o) not in seen:seen[key(o)]=len(uniq);uniq.append(o)
        idx.append(seen[key(o)])
    for c in cases:c['polys']=idx[c['polys'][0]:c['polys'][1]]
    print('distinct',len(uniq),'max t-degree',max(len(o[0]) for o in uniq)-1);json.dump(dict(cases=cases,polys=[dict(coef=o[0],q=[str(o[1]),str(o[2])],scale=o[3]) for o in uniq]),open('tiny_cases.json','w'))
