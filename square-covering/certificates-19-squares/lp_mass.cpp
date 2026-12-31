#include <bits/stdc++.h>
using namespace std; typedef double D;
static int n,q; static D k0; // n=k0*q cells per side
static D *wc,*wh,*wv,*wp; // cell density n*n; h seg (i,j): from (i,j) to (i+1,j) size n*(n+1); v seg (i,j)-(i,j+1) (n+1)*n ; pts
struct T{D x,y,c,s;};
static inline bool chordV(const T&t,D X,D&lo,D&hi){ // |c dx+s dy|<.5, |-s dx+c dy|<.5
  D dx=X-t.x; D a,b; lo=-1e9;hi=1e9;
  if(fabs(t.s)>1e-12){a=(-.5-t.c*dx)/t.s;b=(.5-t.c*dx)/t.s;if(a>b)swap(a,b);lo=max(lo,a);hi=min(hi,b);} else if(fabs(t.c*dx)>=.5)return false;
  a=(-.5+t.s*dx)/t.c;b=(.5+t.s*dx)/t.c;lo=max(lo,a);hi=min(hi,b);
  lo+=t.y;hi+=t.y;return hi>lo;}
static inline bool chordH(const T&t,D Y,D&lo,D&hi){D dy=Y-t.y;D a,b;lo=-1e9;hi=1e9;
  a=(-.5-t.s*dy)/t.c;b=(.5-t.s*dy)/t.c;lo=max(lo,a);hi=min(hi,b);
  if(fabs(t.s)>1e-12){a=(t.c*dy-.5)/t.s;b=(t.c*dy+.5)/t.s;if(a>b)swap(a,b);lo=max(lo,a);hi=min(hi,b);} else if(fabs(t.c*dy)>=.5)return false;
  lo+=t.x;hi+=t.x;return hi>lo;}
static D clipArea(const T&t,D x0,D y0,D x1,D y1){
  D P[12][2]={{x0,y0},{x1,y0},{x1,y1},{x0,y1}};int m=4;D R[12][2];
  D hs[4][3]={{t.c,t.s,.5},{-t.c,-t.s,.5},{-t.s,t.c,.5},{t.s,-t.c,.5}};
  for(auto&h:hs){int r=0;for(int i=0;i<m;i++){D*a=P[i],*b=P[(i+1)%m];D fa=h[0]*(a[0]-t.x)+h[1]*(a[1]-t.y)-h[2],fb=h[0]*(b[0]-t.x)+h[1]*(b[1]-t.y)-h[2];
    if(fa<=0){R[r][0]=a[0];R[r][1]=a[1];r++;}
    if((fa<0&&fb>0)||(fa>0&&fb<0)){D u=fa/(fa-fb);R[r][0]=a[0]+u*(b[0]-a[0]);R[r][1]=a[1]+u*(b[1]-a[1]);r++;}}
    m=r;if(!m)return 0;memcpy(P,R,sizeof(D)*2*m);}
  D A=0;for(int i=1;i+1<m;i++)A+=(P[i][0]-P[0][0])*(P[i+1][1]-P[0][1])-(P[i+1][0]-P[0][0])*(P[i][1]-P[0][1]);return A/2;}
template<class F> static void visit(const T&t,F f){ // f(kind,index,measure)
  D r=(fabs(t.c)+fabs(t.s))/2,h=1.0/q;
  int i0=max(0,(int)floor((t.x-r)*q)),i1=min(n-1,(int)floor((t.x+r)*q)),j0=max(0,(int)floor((t.y-r)*q)),j1=min(n-1,(int)floor((t.y+r)*q));
  for(int i=i0;i<=i1;i++)for(int j=j0;j<=j1;j++){D a=clipArea(t,i*h,j*h,(i+1)*h,(j+1)*h);if(a>0)f(0,i*n+j,a);}
  for(int i=i0;i<=i1+1;i++){D lo,hi;if(!chordV(t,i*h,lo,hi))continue;for(int j=j0;j<=j1;j++){D l=min(hi,(j+1)*h)-max(lo,j*h);if(l>0)f(2,i*n+j,l);if(lo<j*h&&hi>j*h)f(3,i*(n+1)+j,1);}
     int j=j1+1;if(lo<j*h&&hi>j*h)f(3,i*(n+1)+j,1);}
  for(int j=j0;j<=j1+1;j++){D lo,hi;if(!chordH(t,j*h,lo,hi))continue;for(int i=i0;i<=i1;i++){D l=min(hi,(i+1)*h)-max(lo,i*h);if(l>0)f(1,i*(n+1)+j,l);}}
}
static D mass(const T&t){D m=0;visit(t,[&](int k,int i,D a){m+=a*(k==0?wc[i]:k==1?wh[i]:k==2?wv[i]:wp[i]);});return m;}
static D pr[32];static D KK;
// classes: 0 contains the corner, 1 meets both sides near a corner without containing it, 2 meets one side, 3 inside
extern "C" int cls(D x,D y,D th){D c=fabs(cos(th)),s=fabs(sin(th)),r=(c+s)/2;x=min(x,KK-x);y=min(y,KK-y);
  // nearest corner is (0,0) after folding; folding flips the tilt sign but containment test uses true coords
  return -1;}
extern "C" void prices(const D*p,D k){for(int i=0;i<32;i++)pr[i]=p[i];KK=k;}
static D cutT[4]={9,9,9,9};static int nT=0; // tilt thresholds
static bool has(const T&t,D X,D Y){D dx=X-t.x,dy=Y-t.y;return fabs(t.c*dx+t.s*dy)<.5&&fabs(-t.s*dx+t.c*dy)<.5;}
static int cl(const T&t){for(int a=0;a<2;a++)for(int e=0;e<2;e++)if(has(t,a*KK,e*KK))return has(t,a?KK-1:1,e*KK)||has(t,a*KK,e?KK-1:1)?1:0;
  D r=(fabs(t.c)+fabs(t.s))/2;int l=t.x<r,b=t.y<r,R=t.x>KK-r,u=t.y>KK-r,m=l+b+R+u;if(m>=2)return 2;
  if(m==1){D h=KK/2;bool mm=l?has(t,0,h):b?has(t,h,0):R?has(t,KK,h):has(t,h,KK);return (l?3:b?4:R?5:6)+(mm?4:0);}
  return has(t,KK/2,KK/2)?12:11;}
extern "C" void tilts(int m,const D*c){nT=m;for(int i=0;i<m;i++)cutT[i]=c[i];}
extern "C" int klass(D x,D y,D th){return cl({x,y,cos(th),sin(th)});}
extern "C" void setup(int n_,int q_,D*a,D*b,D*c,D*d){n=n_;q=q_;wc=a;wh=b;wv=c;wp=d;}
extern "C" D massAt(D x,D y,D th){return mass({x,y,cos(th),sin(th)});}
extern "C" int row(D x,D y,D th,int*kind,int*idx,D*val){int c=0;visit({x,y,cos(th),sin(th)},[&](int k,int i,D a){kind[c]=k;idx[c]=i;val[c]=a;c++;});return c;}
static D val(D x,D y,D th){T t{x,y,cos(th),sin(th)};return mass(t)-pr[cl(t)]+1;}
// search: random/grid seeds then pattern search. domain: -r<=y<=x<=k0/2
extern "C" int search(D lim,int G,int nth,const D*ths,D thr,unsigned seed,int maxOut,D*out){
  mt19937 g(seed);uniform_real_distribution<D>U(0,1);vector<array<D,4>>all;
  #pragma omp parallel
  {mt19937 gg(seed+7919*(1+
#ifdef _OPENMP
   0
#else
   0
#endif
  ));vector<array<D,4>>loc;
  #pragma omp for schedule(dynamic)
  for(int a=0;a<nth;a++){mt19937 g2(seed+a*31);for(int sg=-1;sg<=1;sg+=2){ if(sg>0&&ths[a]>.785)continue;
    vector<array<D,4>>c;
    for(D x=-.7;x<KK+.7;x+=1.0/G)for(D y=-.7;y<KK+.7;y+=1.0/G){D X=x+U(g2)/G,Y=y+U(g2)/G,th=sg*ths[a];D m=val(X,Y,th);if(m>thr-.12)c.push_back({m,X,Y,th});}
    sort(c.begin(),c.end(),[](auto&p,auto&r){return p[0]>r[0];});
    vector<array<D,4>>kept;
    for(auto&z:c){bool ok=true;for(auto&o:kept)if(hypot(o[1]-z[1],o[2]-z[2])<.12){ok=false;break;}if(ok)kept.push_back(z);if(kept.size()>=130)break;}
    for(auto z:kept){D st=.5/G,sa=.01;for(int it=0;it<60&&st>1e-5;it++){bool im=false;for(int d=0;d<10;d++){D dx=0,dy=0,dt=0;if(d<4){dx=(d==0)-(d==1);dy=(d==2)-(d==3);}else if(d<6)dt=d==4?1:-1;else{dx=2*U(g2)-1;dy=2*U(g2)-1;dt=2*U(g2)-1;}
        D nt=z[3]+dt*sa;if(fabs(nt)>.7854||nt==0)continue;D m=val(z[1]+dx*st,z[2]+dy*st,nt);if(m>z[0]+1e-9){z={m,z[1]+dx*st,z[2]+dy*st,nt};im=true;}}
        if(!im){st/=2;sa/=2;}}
      if(z[0]>thr)loc.push_back(z);}
  }}
  #pragma omp critical
  all.insert(all.end(),loc.begin(),loc.end());}
  sort(all.begin(),all.end(),[](auto&p,auto&r){return p[0]>r[0];});int c=0;for(auto&z:all){if(c>=maxOut)break;for(int i=0;i<4;i++)out[4*c+i]=z[i];c++;}return c;}
