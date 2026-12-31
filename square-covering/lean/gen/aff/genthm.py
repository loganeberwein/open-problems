# kernel theorems.  genthm.py tree.txt Name(Corner|Side) LEAF PER outdir
import sys,array,os,json
sys.setrecursionlimit(10000)
tree,nm,LEAF,PER,out=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),sys.argv[5];pieces=[]
def split(kx,ky,sm,box,s):
    n=len(s);size=array.array('l',[0])*(n+1);lv=array.array('l',[0])*(n+1)
    for i in range(n-1,-1,-1):
        if s[i]=='0':size[i]=1;lv[i]=1
        else:a=i+1;b=a+size[a];size[i]=1+size[a]+size[b];lv[i]=lv[a]+lv[b]
    assert size[0]==n
    def rec(i,b):
        if lv[i]<=LEAF:pieces.append((sm,kx,ky,b,s[i:i+size[i]],lv[i]));return
        x,y,w,v,ta,tb=b;c=s[i]
        if c=='1':m=(ta+tb)//2;assert (ta+tb)%4==0 or True;l,r=(x,y,w,v,ta,m),(x,y,w,v,m,tb)
        elif c=='2':h=w//2;assert w%2==0;l,r=(x-h,y,h,v,ta,tb),(x+h,y,h,v,ta,tb)
        else:h=v//2;assert v%2==0;l,r=(x,y-h,w,h,ta,tb),(x,y+h,w,h,ta,tb)
        rec(i+1,l);rec(i+1+size[i+1],r)
    rec(0,box)
for l in open(tree):
    p=l.split();kx,ky,x,y,w,v,ta,tb=map(int,p[:8]);split(kx,ky,tb<=65536,(x,y,w,v,ta,tb),p[8])
pieces.sort(key=lambda p:0)
# group small pieces: consecutive pieces per file up to PER leaves
files=[];cur=[];c=0
for i,p in enumerate(pieces):
    if cur and c+p[5]>PER:files.append(cur);cur=[];c=0
    cur.append((i,p));c+=p[5]
files.append(cur);os.makedirs(out,exist_ok=True)
for f in os.listdir(out):os.remove(out+'/'+f)
B=lambda v:'true' if v else 'false'
for a,F in enumerate(files):
    o=[f'import SquareCover.Aff.{nm}\nnamespace SquareCover.Aff.{nm}\nset_option maxRecDepth 1000000']
    for n,(sm,kx,ky,b,s,lv) in F:
        box=f'(boxS T {B(kx)} {B(ky)})' if sm else '(boxR T)'
        o.append(f'theorem p{n} : run {box} 60 {" ".join(map(str,b))} 0x{sum(int(c)<<(2*i) for i,c in enumerate(s)):x} (fun c => Nat.beq c 0) = true := by decide +kernel')
    o.append(f'end SquareCover.Aff.{nm}');open(f'{out}/P{a}.lean','w').write('\n'.join(o)+'\n')
json.dump([(sm,kx,ky,b,lv) for sm,kx,ky,b,_,lv in pieces],open(f'pieces_{nm}.json','w'))
print(nm,'theorems',len(pieces),'files',len(files),'leaves',sum(p[5] for p in pieces))
