from cube import *
if __name__=="__main__":
    r,m=int(sys.argv[1]),int(sys.argv[2]);bd=(2*m-4,2*m-5);T=time.time()
    first=[(2,(1,2)),(2,(2,1))];P=[(a,hp) for a in range(m-2,0,-1) for hp in places(m,a,2)]
    P=[x for x in first if x in P]+[x for x in P if x not in first and x!=(1,(1,1))]   # (1,(1,1)): onecls.py
    with Pool(2) as pool:
        for a,hp in P:
            v=solve(pool,r,m,a,hp,bd,lim=1500);print(f"r={r} m={m} a={a} placement={hp}: {v[0]}, {v[1]} subcases, {v[2]} cpu s, wall {time.time()-T:.0f}",flush=True)
