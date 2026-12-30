import pickle,glob,json,sys
import os
HERE=os.path.dirname(os.path.abspath(__file__))+'/'
def clean(F):
    f=lambda t:[x if isinstance(x,(int,str)) else ['L',x[1],x[2]] for x in t]
    return {k:[*(list(y) if isinstance(y,tuple) else y for y in v)] for k,v in F['par'].items()},f(F['base']),[f(t) for t in F['terms']]
D=HERE+'state/';out=[];pts=[];op=[]
def key(f):
    k=f.split('/n_')[1][:-4].split('_');return (len(k[0]),k[0],k[1])
per={}
for f in sorted(glob.glob(D+'n_*.pkl'),key=lambda f:(len(pickle.load(open(f,'rb'))[1])>0,)+key(f)):
    d,o,p,_=pickle.load(open(f,'rb'));a=key(f);nm=a[1].replace('e','=').replace('g','>');op+=[x[0] for x in o];pts+=p;per[(nm,a[2])]=(len(d),len(o),len(p))
    for L,fc,F,w in d:
        P,b,T=({},[],[[]]) if F is None else clean(F);out.append(dict(type=nm,tail=a[2],cell=[list(x) for x in L],forced=[list(x) if isinstance(x,tuple) else x for x in fc],par=P,base=b,terms=T))
# keep the numbering of cells that are already in the file: the Lean files FiveRowNNN refer to it
if os.path.exists(HERE+'five-row-cells.json'):
    k=lambda c:json.dumps(c,sort_keys=True);old=json.load(open(HERE+'five-row-cells.json'))['cells'];now={k(c) for c in out};o=[c for c in old if k(c) in now];ks={k(c) for c in o}
    if len(o)<len(old):print('WARNING: cells disappeared, Lean numbering changes')
    out=o+[c for c in out if k(c) not in ks]
json.dump(dict(cells=out,points=sorted(set(map(tuple,pts))),open=[[list(x) for x in L] for L in op]),open(HERE+'five-row-cells.json','w'),separators=(',',':'))
print(len(out),'cells',len(set(pts)),'points',len(op),'open')

json.dump([[k[0],k[1]]+list(v) for k,v in per.items()],open(HERE+'types.json','w'))
print('complete types',sum(v[1]==0 for v in per.values()),'of',len(per));print({k:v for k,v in per.items() if v[1]})
import collections
print('interior points used:',collections.Counter(len(set(x for t in c['terms'] for x in t if isinstance(x,str))) for c in out),'variables',collections.Counter(len(c['cell'][0])-1 for c in out))
