# For each curve: modular degree of every member of the isogeny class; the optimal curve has the smallest.
import cypari2, json, math, sys
from multiprocessing import Pool
def init():
    global pari; pari=cypari2.Pari(); pari.allocatemem(1200*10**6)
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
def run(x):
    m,N=x[0],x[1]
    try:
        E=pari.ellminimalmodel(pari.ellinit([0,1+m*m,0,m*m,0]))
        L=pari.ellisomat(E)[0]
        degs=[]
        for c in L:
            F=pari.ellminimalmodel(pari.ellinit(c[0])); degs.append(int(pari.ellmoddegree(F)))
        d0=int(pari.ellmoddegree(E)); dmin=min(degs)
        return (m,N,d0,dmin,v2(d0),v2(dmin),len(degs),round(math.log(dmin)/math.log(N),3))
    except Exception as e: return ('ERR',m,str(e)[:60])
if __name__=="__main__":
    r=[x for x in json.load(open("cong.json")) if x[1]<=int(sys.argv[1])]
    out=[]
    with Pool(2,initializer=init) as P:
        f=open('iso_inc.jsonl','w')
        for y in P.imap_unordered(run,sorted(r,key=lambda x:x[1])):
            out.append(y); f.write(json.dumps(y)+'\n'); f.flush()
    ok=[y for y in out if y[0]!='ERR']; json.dump(ok,open("iso.json","w"))
    print("curves",len(ok),"errors",len(out)-len(ok))
    print("class sizes",sorted(set(y[6] for y in ok)))
    print("v2(deg of E_m): max",max(y[4] for y in ok),"| v2(optimal deg): max",max(y[5] for y in ok), "mean", round(sum(y[5] for y in ok)/len(ok),2))
    print("E_m itself optimal in",sum(1 for y in ok if y[2]==y[3]),"of",len(ok))
    print("max log(deg_opt)/log N:",max(y[7] for y in ok))
    for y in sorted(ok,key=lambda y:-y[5])[:8]: print(y)
