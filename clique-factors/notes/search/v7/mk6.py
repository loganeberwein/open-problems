s=open('ta5.py').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
rep("    for c in 'VW':\n        top=conf","    info={}\n    for c in 'VW':\n        top=conf")
rep("M.Add(sum(slots[c])<=one1+e2+3*e3+(4 if top else 3)*ns)",'''outs=N();bc=sum(badcar[c]) if badcar[c] else 0;M.Add(outs<=ns+bc);M.Add(sum(slots[c])<=one1+e2+3*e3+(4*ns if top else 2*ns+outs))
        info[c]=[P,one1,ns,sum(car[c]) if car[c] else 0,outs,[],[],bc]''')
rep("            M.Add(U<=capx)\n","            M.Add(U<=capx)\n            ox=M.NewBoolVar('')\n            if not top: M.Add(U<=capx-1+ox)\n            info[c][5].append(ox);info[c][6].append(U)\n")
rep("    return M,r\n",'''    if conf!='star':
        P,o1,ns,cr,_,_,us,bc=info['V'];outs=info['W'][4]+sum(info['W'][5]);evw=N()
        M.Add(evw>=r-outs);M.Add(3*P+3*o1+4*ns+bc+sum(D[x] for x in HV['V'])>=2*P+cr+sum(slots['V'])+sum(us)+evw)
    return M,r
''')
rep("J=[(c,t) for c in ('star','WV')","J=[(c,t) for c in sys.argv[2].split(',')")
open('ta6.py','w').write(s)
