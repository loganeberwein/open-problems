# Lemma S for every r, on component types. B = star of a high g (e leaves) or none, pairs, isolated.
# Untouched pairs never matter; I0 = isolated vertices outside N. Two more untouched isolated vertices only help. So I0<=6 suffices.
import itertools
from collections import Counter
def comps(star,cN,lN,k,h,i,I0):
    # returns list of components; vertex=(id,label,inN,side)
    C=[];vid=itertools.count();V={}
    def add(lbl,inN,side): v=next(vid);V[v]=(lbl,inN);return (v,side)
    if star is not None:
        C.append([add('g',cN,0)]+[add('l',j<lN,1) for j in range(star)])
    for _ in range(k): C.append([add('p',1,0),add('p',1,1)])
    for _ in range(h): C.append([add('p',1,0),add('p',0,1)])
    for _ in range(i): C.append([add('i',1,0)])
    for _ in range(I0): C.append([add('i',0,0)])
    return C,V
def split(C):  # after deleting a vertex: component falls into pieces
    out=[]
    for c in C:
        out.append(c)
    return out
def run(caps,Nmax,restrictR=False):
    fails=[]
    for star in ([None] if caps is None else range(caps+1)):
      for cN in ((0,) if star is None else (0,1)):
        for lN in (range((star or 0)+1)):
          for k in range(3):
            for h in range(6):
              for i in range(6):
                size=cN+lN+2*k+h+i
                if size>Nmax or size<2: continue
                for I0 in range(7):
                    C,V=comps(star,cN,lN,k,h,i,I0);n=len(V)
                    if n%2==0: continue
                    im=[abs(sum(1 if s==0 else -1 for _,s in c)) for c in C];R={0}
                    for x in im: R={a+b for a in R for b in (x,-x)}
                    if 1 not in R: continue
                    N=[v for v in V if V[v][1]]
                    adj={v:set() for v in V}
                    for c in C:
                        if V[c[0][0]][0]=='g':
                            for v,_ in c[1:]: adj[c[0][0]].add(v);adj[v].add(c[0][0])
                        elif len(c)==2: adj[c[0][0]].add(c[1][0]);adj[c[1][0]].add(c[0][0])
                    opt=[v for v in N if V[v][0] in 'ig'];must=[v for v in N if v not in opt]
                    # balanced colourings of B-y, as (set side0, set side1)
                    cache={}
                    def cols(y):
                        if y in cache: return cache[y]
                        pc=[]
                        for c in C:
                            if y not in [v for v,_ in c]: pc.append(c);continue
                            if V[y][0]=='g': pc+=[[(v,0)] for v,_ in c[1:]]
                            else:
                                r=[(v,s) for v,s in c if v!=y]
                                if r: pc.append(r)
                        L=[]
                        for sg in itertools.product((0,1),repeat=len(pc)):
                            A=[set(),set()]
                            for c,f in zip(pc,sg):
                                for v,s in c: A[s^f].add(v)
                            if len(A[0])==len(A[1]): L.append(A)
                        cache[y]=L;return L
                    for m in range(2**len(opt)):
                        S=must+[v for j,v in enumerate(opt) if m>>j&1]
                        if not any(b not in adj[a] for a,b in itertools.combinations(S,2)): continue
                        # restrictR: isolated solo vertices may be non-solo in the other class: they may not serve as y1
                        win=False;Ys=[y for y in S if not(restrictR and V[y][0]=='i')]
                        if restrictR and not any(b not in adj[a] for a in Ys for b in S if b!=a): continue
                        for y in Ys:
                            oth=[z for z in S if z!=y and z not in adj[y]]
                            if not oth: continue
                            for A in cols(y):
                                for a in (0,1):
                                    w=[v for v in N if v in A[a]]
                                    if not w: win=True;break
                                    if len(w)==1:
                                        c=w[0]
                                        if c in S and c not in adj[y]: win=True;break
                                        if V[c][0]!='g' and not adj[c]&A[1-a]: win=True;break
                                if win: break
                            if win: break
                        if not win: fails.append(dict(star=star,g=cN,gsolo=int(any(V[v][0]=='g' and v in S for v in V)),leaves=lN,k=k,h=h,iso=i,isoS=sum(V[v][0]=='i' for v in S),I0=I0,size=size))
    return fails
def cond(f,x):   # necessary conditions used in the integer programs
    allI=f['I0']==0 and f['size']==5
    p3=f['g']==1 and f['k']+f['leaves']>=3
    b3=f['star']==3 and f['size']==5 and f['k']==2 and f['iso']==0 and f['I0']==1
    return allI or p3 or b3
print("B normal, |N|<=4:",run(None,4)); F=run(None,5);print("B normal, |N|<=5: failures",len(F),"all of type allI:",all(f['I0']==0 and f['size']==5 for f in F))
print("B normal, |N|<=4, y1 restricted to e=1 vertices:",run(None,4,True))
F=run(3,5);print("x3 in B (e<=3), |N|<=5: failures",len(F),"violating condition:",[f for f in F if not cond(f,3)][:5], 'b3 types',sum(f['I0']==1 and f['size']==5 and not(f['g'] and f['k']+f['leaves']>=3) for f in F))
F=run(4,4);print("x2 in B (e<=4), |N|<=4: failures",len(F),"not (g in N with >=3 leaves) :",[f for f in F if not(f['g'] and f['k']+f['leaves']>=3)])
