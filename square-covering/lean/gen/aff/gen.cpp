// Second-order box tree for the corner/side inequality.  Floating-point search with the same bounds and pads as Aff.lean; the exact check is Lean's.
// usage: gen measure.txt eps side(0/1) T0 sample out
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;typedef double D;typedef long long ll;
static const D U=16777216.,TU=1048576.;static const int NA=36,NB=40,NG=26;// translates 0..NG-1 = gx+3
static int R4,Hh,sidem;static D W,LIMV;static vector<D> lam[3],al,bn,bf;static map<pair<int,int>,D> cl,Hs;
static D rowb(int j,int x){int r=((x%4)+4)%4;return(r==0||r==3)?bn[j]:bf[j];}
static D cell(int i,int j){if(sidem)return j<0?0:j<Hh?al[j]:W;if(i<0||j<0)return 0;if(i<R4&&j<R4){auto p=cl.find({i,j});return p==cl.end()?0:p->second;}if(i<j)swap(i,j);return j<Hh?al[j]:W;}
static D lc(int a,int j){int r=((a%4)+4)%4;return lam[r==0?0:r==2?2:1][j];}
static D hseg(int i,int j){if(sidem)return j<0||j>=Hh?0:rowb(j,i);if(i<0||j<0)return 0;if(i<R4&&j<R4){auto p=Hs.find({i,j});return p==Hs.end()?0:p->second;}if(i>=R4&&j<Hh)return rowb(j,i);if(j>=R4&&i<Hh)return lc(j,i);return 0;}
static D vseg(int a,int b){if(sidem)return b<0||b>=Hh?0:lc(a,b);return hseg(b,a);}
// tables: line a (0..NA-1, a = gx' + i'), piece b (0..NB-1, b = gy' + j') ; a,b offsets: line index = a-6, piece index = b-7 in quarter units (gx=gx'-3, line gx+i, i=i'-3 ; j=j'-4)
static float WV[4][NA][NB],WH[4][NA][NB];static D CV[4][NA][NB+1],CH[4][NA][NB+1];static float DP[7][7][4][NG][NG];static float LMt[4][NG][NG],LT[4][NG][NG];
struct Fm{D a,x,y,t;D S()const{return fabs(x)+fabs(y)+fabs(t);}};
struct Enc{D m,h,d;};
static Enc enc(D(*f)(D),D ta,D tb){D a=floor(U*f(ta)),b=floor(U*f(tb)),m=floor(U*f((ta+tb)/2));return{m,floor((b-a)/2),floor(fabs(a+b-2*m)/2)+4};}
static D fs(D t){return 2*t/(1+t*t);}static D fc(D t){return(1-t*t)/(1+t*t);}static D fA1(D t){return(1+t*t)/(4*t);}static D fB1(D t){return(1-t*t)/(2*t);}static D fA2(D t){return(1+t*t)/(2*(1-t*t));}static D fB2(D t){return 2*t/(1-t*t);}static D fK(D t){return 4*t*t/(1-t*t*t*t);}
// product enclosure e=(e0+d xi)
static void prod(const Enc&E,D e0,D d,D&a0,D&ax,D&at,D&r){a0=floor(E.m*e0/U);ax=floor(E.m*d/U);at=floor(E.h*e0/U);r=floor((fabs(E.h)*d+E.d*(fabs(e0)+d))/U)+4;}
struct Bx{int kx,ky;D x,y,dx,dy,ta,tb;};// units U and TU ; integers
struct End{bool vert;int i,sg;bool cst;int j;Fm f;D z;};
static thread_local float T[4][NG*NG];static thread_local ll cntE=0;
static bool ok(const Bx&b){D ta=b.ta/TU,tb=b.tb/TU,tm=(ta+tb)/2;bool sm=b.tb<=TU/16;if(sm){D sa=floor(U*fs(ta));if(!b.kx&&(16*(b.x+b.dx)<=9*sa||16*(U/4-b.x+b.dx)<=9*sa))return true;if(!b.ky&&(16*(b.y+b.dy)<=9*sa||16*(U/4-b.y+b.dy)<=9*sa))return true;}
  Enc A2=enc(fA2,ta,tb),B2=enc(fB2,ta,tb),A1{},B1{},K{},Cc{},Ss{};if(!sm){A1=enc(fA1,ta,tb);B1=enc(fB1,ta,tb);}else{K=enc(fK,ta,tb);Cc=enc(fc,ta,tb);Ss=enc(fs,ta,tb);}
  // coordinate forms
  auto crd=[&](int k,D c,D d,bool isx,D&r)->Fm{if(!k){r=0;return isx?Fm{c,d,0,0}:Fm{c,0,d,0};}D a0,ax,at;prod(Ss,c,d,a0,ax,at,r);return isx?Fm{a0,ax,0,at}:Fm{a0,0,ax,at};};
  D rx,ry;Fm X=crd(b.kx,b.x,b.dx,true,rx),Y=crd(b.ky,b.y,b.dy,false,ry);
  static thread_local vector<End> es;es.clear();
  for(int vert=0;vert<2;vert++){int k=vert?b.kx:b.ky;D c=vert?b.x:b.y,d=vert?b.dx:b.dy;const Fm&Al=vert?Y:X;D ral=vert?ry:rx;D sg=vert?1:-1;
    for(int p=-3;p<=4;p++){if(sm&&(k?abs(p)>2:(p<-1||p>2)))continue;Fm H[2],L[2];int nh=0,nl=0;
      auto mk=[&](D a0,D at,D q0,D qx,D qt,D r,bool up){Fm f=Al;f.a+=a0+q0+(up?r:-r);f.t+=at+qt;if(vert)f.x+=qx;else f.y+=qx;return f;};
      D q0,qx,qt,r;
      if(!sm||!k){D e0=c-p*U/4;prod(B2,e0,d,q0,qx,qt,r);r+=A2.d+ral;H[nh++]=mk(A2.m,A2.h,-sg*q0,-sg*qx,-sg*qt,r,true);L[nl++]=mk(-A2.m,-A2.h,-sg*q0,-sg*qx,-sg*qt,r,false);
        if(!sm){prod(B1,e0,d,q0,qx,qt,r);r+=A1.d+ral;H[nh++]=mk(A1.m,A1.h,sg*q0,sg*qx,sg*qt,r,true);L[nl++]=mk(-A1.m,-A1.h,sg*q0,sg*qx,sg*qt,r,false);}}
      else{prod(K,c,d,q0,qx,qt,r);D bm=floor(B2.m*p/4),bh=floor(B2.h*p/4);r+=A2.d+ral+B2.d+2;H[nh++]=mk(A2.m+sg*bm,A2.h+sg*bh,-sg*q0,-sg*qx,-sg*qt,r,true);L[nl++]=mk(-A2.m+sg*bm,-A2.h+sg*bh,-sg*q0,-sg*qx,-sg*qt,r,false);
        if(abs(p)==2){prod(Cc,c,d,q0,qx,qt,r);r+=ral;D m=(b.ta+b.tb)*4,h=(b.tb-b.ta)*4;// t/2 in units U : t*8 ; mid 4(ta+tb)
          if((p>0)==(vert==1))H[nh++]=mk(m,h,sg*q0,sg*qx,sg*qt,r,true);else L[nl++]=mk(-m,-h,sg*q0,sg*qx,sg*qt,r,false);}}
      int ih=0,il=0;if(nh>1&&H[1].a<H[0].a)ih=1;if(nl>1&&L[1].a>L[0].a)il=1;D uh=H[ih].a+H[ih].S(),dl=L[il].a-L[il].S();Fm&h=H[ih],&l=L[il];
      bool lin=h.a-l.a-fabs(h.x-l.x)-fabs(h.y-l.y)-fabs(h.t-l.t)>=0;
      if(!lin){for(int q=0;q<nh;q++)uh=min(uh,H[q].a+H[q].S());for(int q=0;q<nl;q++)dl=max(dl,L[q].a-L[q].S());if(uh<=dl)continue;}
      auto put=[&](int s,const Fm&f,D z){D lo=floor((f.a-f.S())*4/U),hi=floor((f.a+f.S())*4/U);bool cst=!lin||lo!=hi;es.push_back({(bool)vert,p+3,s,cst,(int)(cst?floor(z*4/U):lo),f,z});};
      put(1,h,uh);put(-1,l,dl);}}
  // areas
  D c=fc(tm),s=fs(tm);D xc=X.a,yc=Y.a,ex=X.S()+rx,ey=Y.S()+ry,dt=(b.tb-b.ta)*8;D eu=dt+c*ex+s*ey+4,ev=dt+s*ex+c*ey+4;float Ap[7][7],Am[7][7];
  for(int w=0;w<2;w++){D hu=(U/2+(w?-eu:eu))/U,hv=(U/2+(w?-ev:ev))/U,cx=xc/U,cy=yc/U;D PX[4]={cx+hu*c-hv*s,cx-hu*c-hv*s,cx-hu*c+hv*s,cx+hu*c+hv*s},PY[4]={cy+hu*s+hv*c,cy-hu*s+hv*c,cy-hu*s-hv*c,cy+hu*s-hv*c};
    for(int i=0;i<7;i++)for(int j=0;j<7;j++){D qx[14],qy[14],rx_[14],ry_[14];int m=4;copy(PX,PX+4,qx);copy(PY,PY+4,qy);D x0=(i-3)*.25,y0=(j-3)*.25,lm[4]={x0,-x0-.25,y0,-y0-.25};
      for(int e=0;e<4&&m;e++){int r=0;D sg=e&1?-1:1;for(int a=0;a<m;a++){int n=(a+1)%m;D A=(e<2?qx[a]:qy[a])*sg-lm[e],B=(e<2?qx[n]:qy[n])*sg-lm[e];if(A>=0)rx_[r]=qx[a],ry_[r++]=qy[a];if((A>0&&B<0)||(A<0&&B>0)){D t=A/(A-B);rx_[r]=qx[a]+t*(qx[n]-qx[a]);ry_[r++]=qy[a]+t*(qy[n]-qy[a]);}}m=r;copy(rx_,rx_+r,qx);copy(ry_,ry_+r,qy);}
      D A=0;for(int a=1;a+1<m;a++)A+=(qx[a]-qx[0])*(qy[a+1]-qy[0])-(qx[a+1]-qx[0])*(qy[a]-qy[0]);(w?Am:Ap)[i][j]=max(0.,A/2);}}
  for(int r=0;r<4;r++){for(int k=0;k<4;k++)fill(T[k],T[k]+NG*NG,0.f);
    for(auto&e:es){auto*Wt=e.vert?WV[r]:WH[r];auto*Ct=e.vert?CV[r]:CH[r];D z=(e.cst?e.z:e.f.a)/U-e.j*.25;
      for(int g=0;g<NG;g++)for(int o=0;o<NG;o++){int id=e.vert?g*NG+o:o*NG+g;float w=Wt[g+e.i][o+e.j+4];T[0][id]+=e.sg*(Ct[g+e.i][o+e.j+4]+w*z);if(!e.cst){T[1][id]+=e.sg*w*e.f.x/U;T[2][id]+=e.sg*w*e.f.y/U;T[3][id]+=e.sg*w*e.f.t/U;}}}
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(Ap[i][j]>0){const float*d=&DP[i][j][r][0][0];float p=Ap[i][j],m=Am[i][j];for(int id=0;id<NG*NG;id++)T[0][id]+=d[id]>0?d[id]*p:d[id]*m;}
    const float*lm=&LMt[r][0][0],*lt=&LT[r][0][0];for(int id=0;id<NG*NG;id++)if(T[0][id]+lm[id]+fabsf(T[1][id])+fabsf(T[2][id])+fabsf(T[3][id])>lt[id]){if(b.tb-b.ta<3&&getenv("DBG"))printf("r%d gx %ld gy %ld T %.4f %.4f %.4f %.4f lm %.1f\n",r,id/NG-3l,id%NG-3l,T[0][id],T[1][id],T[2][id],T[3][id],lm[id]);return false;}}
  return true;}
static atomic<long> fails(0);
static void go(const Bx&b,int dep,string&o){if(ok(b)){o+='0';return;}if(dep>45||fails>4){if(fails<4)printf("fail %d%d x %.6f y %.6f t %.7f w %.1f %.1f %.1f\n",b.kx,b.ky,b.x/U,b.y/U,b.ta/TU,b.dx,b.dy,b.tb-b.ta);fails++;return;}
  Bx a=b,c=b;D wt=(b.tb-b.ta)*16*(b.tb<=TU/16?3:1),wx=2*b.dx,wy=2*b.dy;
  if(wt>=wx&&wt>=wy&&b.tb-b.ta>=4){o+='1';a.tb=c.ta=(b.ta+b.tb)/2;}else if(wx>=wy){o+='2';a.dx=c.dx=b.dx/2;a.x-=a.dx;c.x+=c.dx;}else{o+='3';a.dy=c.dy=b.dy/2;a.y-=a.dy;c.y+=c.dy;}go(a,dep+1,o);go(c,dep+1,o);}
int main(int ac,char**av){ifstream f(av[1]);int R;f>>W>>R>>Hh;R4=4*R;auto rd=[&](vector<D>&v){v.resize(Hh);for(auto&x:v)f>>x;};for(auto&l:lam)rd(l);rd(al);rd(bn);rd(bf);int m;f>>m;while(m--){int i,j;D v;f>>i>>j>>v;cl[{i,j}]=v;}f>>m;while(m--){int i,j;D v;f>>i>>j>>v;Hs[{i,j}]=v;}
  D eps=atof(av[2]);sidem=atoi(av[3]);D T0=atof(av[4]);int smp=atoi(av[5]);LIMV=W*eps-W*4e-6*(sidem?.25:1);
  int Kc=NG-1-6;/* translate gx=-3..22 ; rotation centre: g -> 19-g */
  for(int r=0;r<4;r++){
    auto CE=[&](int a,int b){for(int q=0;q<r;q++){int t=a;a=b;b=Kc-t;}return cell(a,b);};
    auto SEG=[&](bool vert,int a,int b){for(int q=0;q<r;q++){if(vert){int na=b,nb=Kc+1-a;vert=false;a=na;b=nb;}else{int na=b,nb=Kc-a;vert=true;a=na;b=nb;}}return vert?vseg(a,b):hseg(a,b);};
    for(int a=0;a<NA;a++){CV[r][a][0]=CH[r][a][0]=0;for(int b=0;b<NB;b++){WV[r][a][b]=SEG(true,a-6,b-7);WH[r][a][b]=SEG(false,b-7,a-6);CV[r][a][b+1]=CV[r][a][b]+WV[r][a][b]*.25;CH[r][a][b+1]=CH[r][a][b]+WH[r][a][b]*.25;}}
    for(int gx=0;gx<NG;gx++)for(int gy=0;gy<NG;gy++){vector<pair<D,D>> z;D S=0;D cc[7][7];for(int i=0;i<7;i++)for(int j=0;j<7;j++){cc[i][j]=CE(gx-3+i-3,gy-3+j-3);D dd=hypot(i-3,j-3)*.25,w=exp(-pow((dd-.6)/.17,2));z.push_back({cc[i][j],w});S+=w;}
      sort(z.begin(),z.end());D q=0,la=0;for(auto&a:z){q+=a.second;if(q>=S/2){la=a.first;break;}}LMt[r][gx][gy]=la-W;for(int i=0;i<7;i++)for(int j=0;j<7;j++)DP[i][j][r][gx][gy]=cc[i][j]-la;
      bool act=la!=W;for(auto&u:cc)for(D v:u)act|=v>la;for(int i=0;i<8;i++)for(int j=0;j<9;j++){// line i-3 quarters from the cell, piece j-4..j-3 ; distance from the cell [0,1]^2
        D p=i-3,dl=max({0.,-p,p-1}),q0=j-4,dp=max({0.,-(q0+1),q0-1});if(hypot(dl,dp)*.25<.7072)act|=WV[r][gx+i][gy+j]>0||WH[r][gy+i][gx+j]>0;}LT[r][gx][gy]=act?LIMV:max(LIMV,0.);}}
  vector<Bx> B;vector<string> nm;const D P9=9*U/16;for(int kx=0;kx<2;kx++)for(int ky=0;ky<2;ky++)for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int m=0;m<8;m++){if(!kx&&ky)continue;if(kx&&i<2)continue;if(kx&&ky&&j<2)continue;if(!kx&&!ky&&(i>1||j>1))continue;
    Bx b;b.kx=kx;b.ky=ky;auto rr=[&](int k,int i,D&x,D&d){if(k){x=-P9+(i+.5)*P9/2;d=P9/4;}else{x=(i+.5)*U/16;d=U/32;}};rr(kx,i,b.x,b.dx);rr(ky,j,b.y,b.dy);b.ta=TU/128*m;b.tb=TU/128*(m+1);if(b.tb<=T0*TU)continue;B.push_back(b);}
  for(int m=0;m<46;m++)for(int i=0;i<4;i++)B.push_back({0,0,(1+2*(i&1))*U/32,(1+2*(i>>1))*U/32,U/32,U/32,TU/16+m*TU/128,TU/16+(m+1)*TU/128});
  if(smp>1){mt19937 g(3);vector<Bx> C;for(auto&b:B)for(int k=0;k<8;k++){Bx c=b;c.dx/=2;c.dy/=2;c.x+=(k&1?1:-1)*c.dx;c.y+=(k&2?1:-1)*c.dy;D m=(b.ta+b.tb)/2;if(k&4)c.ta=m;else c.tb=m;if(g()%smp==0)C.push_back(c);}B=C;}
  vector<string> O(B.size());long a1=0,a2=0;double t0=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,1) reduction(+:a1,a2)
  for(size_t i=0;i<B.size();i++){go(B[i],0,O[i]);long n=count(O[i].begin(),O[i].end(),'0');if(B[i].tb<=TU/16)a1+=n;else a2+=n;}
  printf("eps %g side %d small %ld other %ld x%d => %ld %s %.0fs\n",eps,sidem,a1,a2,smp,(a1+a2)*smp,fails?"FAIL":"ok",omp_get_wtime()-t0);
  if(ac>6&&!fails){ofstream o(av[6]);for(size_t i=0;i<B.size();i++){auto&b=B[i];o<<b.kx<<" "<<b.ky<<" "<<(ll)b.x<<" "<<(ll)b.y<<" "<<(ll)b.dx<<" "<<(ll)b.dy<<" "<<(ll)b.ta<<" "<<(ll)b.tb<<" "<<O[i]<<"\n";}}}
