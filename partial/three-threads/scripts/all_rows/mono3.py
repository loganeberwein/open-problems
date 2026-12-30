from rules import *
def j(l):
    cs=corners(l);res=[]
    for o in (cs,cs[::-1]):
        L=[rr(GG(l,(c,),tuple(sorted(o[:i])))) for i,c in enumerate(o)];res.append(all(x is not None for x in L) and all(comp(a,b) for a,b in itertools.combinations(L,2)))
    return l,any(res)
if __name__=="__main__":
    print((9,6,5,5),[''.join(str(x+1) for x in p) for p in good((9,6,5,5))],(8,6,4,3,3),[''.join(str(x+1) for x in p) for p in good((8,6,4,3,3))])
    tot=0;bad=[]
    for n in range(6,int(sys.argv[1])+1):
        J=[l for k in range(3,n) for l in parts(n,k) if len(corners(l))==3]
        with Pool(2) as p:o=p.map(j,J,16)
        tot+=len(J);bad+=[l for l,x in o if not x]
    print('3 corners, |l|<=',sys.argv[1],':',tot,'shapes, neither monotone order works:',bad)
