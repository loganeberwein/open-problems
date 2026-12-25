# Rayleigh ratio rho = Z0*Zef/(Ze*Zf) for S8 (binary affine cube with one vector changed), independent sets/bases with weights
import itertools,random,math
def rank2(vs):
    b=[]
    for v in vs:
        for x in b: v=min(v,v^x)
        if v:b.append(v)
    return len(b)
# S8: columns of [I4 | J-I with last column all ones]: unique non-tipless; standard rep over GF(2)
S8=[1,2,4,8, 0b1110,0b1101,0b1011,0b1111]
AG=[1,2,4,8,0b1110,0b1101,0b1011,0b0111]
def ind(M):
    return [S for k in range(5) for S in itertools.combinations(range(len(M)),k) if rank2([M[i] for i in S])==k]
for name,M in(('S8',S8),('AG32',AG)):
    I=ind(M);B=[S for S in I if len(S)==4]
    best=(0,)
    for fam,F in(('bases',B),('indep',I)):
        r=[]
        for e,f in itertools.combinations(range(8),2):
            z=[0]*4
            for S in F: z[(e in S)+2*(f in S)]+=1
            r.append((z[0]*z[3]/(z[1]*z[2]),e,f,z))
        print(name,fam,len(F),max(r))
    def rho(w,e,f,F):
        z=[0]*4
        for S in F: z[(e in S)+2*(f in S)]+=math.prod(w[i] for i in S if i not in(e,f))
        return z[0]*z[3]/(z[1]*z[2])
    random.seed(1)
    for fam,F in(('bases',B),('indep',I)):
        top=(0,)
        for e,f in itertools.combinations(range(8),2):
            w=[1.]*8;c=rho(w,e,f,F)
            for it in range(1500):
                v=[x*math.exp(random.gauss(0,.3)) for x in w];d=rho(v,e,f,F)
                if d>c:w,c=v,d
            top=max(top,(c,e,f,[round(x,3) for x in w]))
        print(name,fam,'optimized',top)
