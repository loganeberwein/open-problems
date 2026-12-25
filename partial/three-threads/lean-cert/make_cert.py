"""Build the integer certificate from separators.json. Python integers only.
Writes  rows.json.gz        {"n": {"k": [coefficients of D_{n,k}/t, highest degree first]}}
        sign_tests.tsv.gz   one line per sign test: n role k i A e sign   (value = 2^(e d) p(-A/2^e))
        Cert/N###.lean      one kernel-checkable file per n in the range given
usage: python3 make_cert.py separators.json OUTDIR LEAN_NMIN LEAN_NMAX"""
import sys,json,gzip,os
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sep_verify as V
def rows(k):
    F={0:[1]+[0]*V.N}
    for q in range(1,V.N+2):F[q]=V.fvals(k,q)
    return k,{n:V.row(F,n)[1:-1][::-1] for n in range(max(6,k),V.N+1) if k<=n//2+1 or k==n}
if __name__=="__main__":
    S={int(n):v for n,v in json.load(open(sys.argv[1])).items()};out=sys.argv[2];lo,hi=int(sys.argv[3]),int(sys.argv[4]);os.makedirs(out+"/Cert",exist_ok=True)
    R={}
    if os.path.exists(out+"/rows.json.gz") and "--reuse" in sys.argv:
        R={int(n):{int(k):c for k,c in r.items()} for n,r in json.load(gzip.open(out+"/rows.json.gz","rt")).items()}
    else:
      with Pool(2) as P:
        for k,r in P.imap_unordered(rows,range(3,V.N+1)):
            for n,c in r.items():R.setdefault(n,{})[k]=c
    # representatives: 3<=k<=n//2+1, and k=n (the same row as k=n//2+1; kept so that the count equals that of sep_verify.py)
    for n in R: R[n]={k:R[n][k] for k in sorted(R[n])}
    json.dump({str(n):{str(k):c for k,c in R[n].items()} for n in sorted(R)},gzip.open(out+"/rows.json.gz","wt"),separators=(",",":"))
    t=0
    with gzip.open(out+"/sign_tests.tsv.gz","wt") as f:
        f.write("n\trole\tk\ti\tA\te\tsign\n")
        for n in sorted(S):
            d=n-3
            for role,rr,sg in(("lower",R[n],lambda i:(-1)**(d-i//2)),("upper",R[n+1],lambda i:(-1)**(d+1-(i+1)//2))):
                for k in rr:
                    for i,(a,e) in enumerate(S[n],1): f.write(f"{n}\t{role}\t{k}\t{i}\t{-a}\t{e}\t{sg(i)}\n");t+=1
    print("sign tests written:",t)
    L=lambda c:"["+",".join(map(str,c))+"]"
    for n in range(lo,hi+1):
        with open(f"{out}/Cert/N{n:03d}.lean","w") as f:
            f.write(f"import SignCert\n-- n = {n}. Row a_k is D_(n,k)/t, row b_k is D_(n+1,k)/t, highest coefficient first.\nnamespace SignCert.N{n}\nset_option maxRecDepth 100000\n")
            f.write(f"def seps : List (Nat × Nat) := [{','.join(f'({-a},{e})' for a,e in S[n])}]\ntheorem hseps : sepsOK {n} seps = true := by decide +kernel\n")
            for p,fn,rr in(("a","lowerRow",R[n]),("b","upperRow",R[n+1])):
                for k,c in rr.items(): f.write(f"def {p}{k} : List Nat := {L(c)}\ntheorem h{p}{k} : {fn} {n} seps {p}{k} = true := by decide +kernel\n")
            ch=lambda p,ks:"".join(f"all_cons h{p}{k} (" for k in ks)+"all_nil"+")"*len(ks)
            la,lb=(",".join(p+str(k) for k in rr) for p,rr in(("a",R[n]),("b",R[n+1])))
            f.write(f"theorem cert : Certified {n} seps [{la}] [{lb}] :=\n  ⟨hseps, {ch('a',list(R[n]))}, {ch('b',list(R[n+1]))}⟩\nend SignCert.N{n}\n")
