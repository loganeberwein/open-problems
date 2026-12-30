from fibre import *
def rm(l,i):m=list(l);m[i]-=1;return tuple(m)
def cor(l):return [i for i in range(3) if l[i]>0 and (i==2 or l[i]>l[i+1])]
def betas(l):
    """box chain polynomials relative to C_l : G-basis (m+1)^2(m+2), (m+1)^2(m+l1+1), (m+1)(m+l2+1)(m+l1+1), (m+l3+1)(m+l2+1)(m+l1+1)"""
    a,b,c=l;return [fac([1,1,2]),fac([1,1,a+1]),fac([1,b+1,a+1]),fac([c+1,b+1,a+1])]
def test(l,c,ts,extra=True):
    A=rm(l,c);ks=[rm(A,i) for i in cor(A)];ref=tuple(max(0,x-2) for x in l)
    def up(p):
        for a,b in zip(A,ref):p=pm(p,fac(range(b+1,a+1)))
        return p
    pA=poly(A,ref);pos=[pm([Q(0),Q(1)],pA)];nm=['mA']           # sign of H wanted
    for k in ks:pos.append([-x for x in poly(k,ref)]);nm.append('-K%s'%(k,))
    if extra:
        B=betas(A);pos+= [up(B[0]),[-x for x in up(B[3])]];nm+=['b0','-b3']
    H=poly(l,ref);res=[]
    for t in ts:
        a=reduce(pA,ref,t);j=max(range(3),key=lambda i:a[i]!=0 and abs(a[i]) or 0)
        def q(p,w=0):
            v=reduce(p,ref,t);f=v[j]/a[j];v=[x-f*y for x,y in zip(v,a)];del v[j];return v
        # weights: size n element H carries 1/(1-t)^{n+1}; A: 1/(1-t)^n, K: 1/(1-t)^{n-1}: all positive factors for t<0 -> signs unchanged
        h=q(H);V=[q(p) for p in pos];cr=lambda u,v:u[0]*v[1]-u[1]*v[0];ok=[]
        for x,y in itertools.combinations(range(len(V)),2):
            d=cr(V[x],V[y])
            if d!=0 and cr(h,V[y])/d>=0 and cr(V[x],h)/d>=0:ok.append((nm[x],nm[y]))
        res.append((float(t),ok))
    return res
if __name__=="__main__":
    ts=[-Q(1,1000),-Q(1,100),-Q(1,10),-Q(1,3),-Q(1),-Q(3),-Q(10),-Q(100),-Q(10000)]
    for l,c in [((16,14,14),2),((20,9,9),2),((12,12,5),1),((20,20,4),1),((13,9,6),0),((13,9,6),1),((13,9,6),2),((16,14,14),0),((20,20,4),2)]:
        print(l,'remove',c+1)
        for t,o in test(l,c,ts):print('   ',t,o)
