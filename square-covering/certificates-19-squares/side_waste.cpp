// minimal waste near one side: 4 boundary squares (2 contain corners) + m inner squares, region |x-L/2| < L/2 - y (between the diagonals)
#include <bits/stdc++.h>
using namespace std;typedef double D;static mt19937_64 g;static D U(){return uniform_real_distribution<D>(0,1)(g);}static D Z(){return normal_distribution<D>()(g);}
static D L,M,w;static int n;static vector<array<float,3>> P;static D ST;// x,y,inbox
static D MU=0,CAP=1.42,pot=0,lin=0;
static void grid(D st){ST=st;P.clear();for(D x=-1.2+st/2;x<L+1.2;x+=st)for(D y=-1.2+st/2;y<L/2;y+=st)if(fabs(x-L/2)<L/2-y)P.push_back({(float)x,(float)y,(float)(y>0&&x>0&&x<L)});}
static D waste=0,unc=0;
static D f(const vector<D>&z,vector<D>&G){int N=P.size();static vector<float> S;S.assign(N,0);static vector<vector<float>> I;I.resize(n);fill(G.begin(),G.end(),0.);D iw=1/w;
  for(int k=0;k<n;k++){I[k].assign(N,0);D c=cos(z[3*k+2]),s=sin(z[3*k+2]),X=z[3*k],Y=z[3*k+1];for(int i=0;i<N;i++){D dx=P[i][0]-X,dy=P[i][1]-Y;if(dx*dx+dy*dy>.8)continue;D u=(.5-fabs(c*dx+s*dy))*iw,v=(.5-fabs(-s*dx+c*dy))*iw;if(u<-9||v<-9)continue;float q=1/((1+exp(-u))*(1+exp(-v)));I[k][i]=q;S[i]+=q;}}
  D F=0;waste=unc=pot=0;static vector<float> dS;dS.assign(N,0);for(int i=0;i<N;i++){D e=S[i]-P[i][2];waste+=e;D dd=1;if(P[i][2]&&e<0){unc-=e;dd-=M;}dS[i]=dd;}waste*=ST*ST;unc*=ST*ST;F=waste+M*unc;D a2=ST*ST;
  for(int k=0;k<n;k++){D c=cos(z[3*k+2]),s=sin(z[3*k+2]),X=z[3*k],Y=z[3*k+1];for(int i=0;i<N;i++)if(I[k][i]>0){D dx=P[i][0]-X,dy=P[i][1]-Y,a=c*dx+s*dy,b=-s*dx+c*dy,su=a>0?1:-1,sv=b>0?1:-1;D pu=1/(1+exp(-(.5-fabs(a))*iw)),pv=1/(1+exp(-(.5-fabs(b))*iw));D gu=-I[k][i]*(1-pu)*su*iw,gv=-I[k][i]*(1-pv)*sv*iw,q=dS[i]*a2;G[3*k]+=q*(gu*-c+gv*s);G[3*k+1]+=q*(gu*-s+gv*-c);G[3*k+2]+=q*(gu*b+gv*-a);}
    // constraints
    auto pen=[&](D v,D gx,D gy,D gt){if(v>0){F+=1e4*v*v;G[3*k]+=2e4*v*gx;G[3*k+1]+=2e4*v*gy;G[3*k+2]+=2e4*v*gt;}};
    if(k<2){D cx=k?L:0;D dx=cx-X,dy=-Y,a=c*dx+s*dy,b=-s*dx+c*dy;D sa=a>0?1:-1,sb=b>0?1:-1;pen(fabs(a)-.5,-c*sa,-s*sa,b*sa);pen(fabs(b)-.5,s*sb,-c*sb,-a*sb);}
    else {D r=(fabs(c)+fabs(s))/2,rt=(-(c>0?1:-1)*s+(s>0?1:-1)*c)/2;if(k>=4)pen(r-Y,0,-1,rt);}}
  {int NL=(int)(L/ST*2);D dl=L/NL;static vector<D> SS;SS.assign(NL,0);D wl=max(w,.002);auto ins=[&](int k,D x,D*gr){D c=cos(z[3*k+2]),s=sin(z[3*k+2]),dx=x-z[3*k],dy=-z[3*k+1],a=c*dx+s*dy,b=-s*dx+c*dy;D ea=(.5-fabs(a))/wl,eb=(.5-fabs(b))/wl;if(ea<-12||eb<-12)return 0.;D pu=1/(1+exp(-ea)),pv=1/(1+exp(-eb)),q=pu*pv;if(gr){D gu=-q*(1-pu)*(a>0?1:-1)/wl,gv=-q*(1-pv)*(b>0?1:-1)/wl;gr[0]=gu*-c+gv*s;gr[1]=gu*-s+gv*-c;gr[2]=gu*b+gv*-a;}return q;};
   for(int i=0;i<NL;i++)for(int k=0;k<4;k++)SS[i]+=ins(k,(i+.5)*dl,0);lin=0;const D ML=6;for(int i=0;i<NL;i++)if(SS[i]<1){lin+=(1-SS[i])*dl;for(int k=0;k<4;k++){D gr[3]={0,0,0};if(ins(k,(i+.5)*dl,gr)>0)for(int j=0;j<3;j++)G[3*k+j]-=ML*dl*gr[j];}}F+=ML*lin;}
  if(MU>0){auto reach=[&](int k,const D*q,int ver){D c=cos(q[2]),s=sin(q[2]),b=1e9;D x0=k?L:0;D nx[4]={c,-c,-s,s},ny[4]={s,-s,c,-c};D dx=ver?0:(k?-1:1),dy=ver?1:0;for(int i=0;i<4;i++){D ad=nx[i]*dx+ny[i]*dy;if(ad>1e-9)b=min(b,(.5-(nx[i]*(x0-q[0])-ny[i]*q[1]))/ad);}return min(max(b,0.),CAP);};
    auto psi=[&](int k,const D*q){return MU*(reach(k,q,0)-reach(k,q,1));};
    for(int k=0;k<2;k++){D p0=psi(k,&z[3*k]);F+=p0;pot+=p0;for(int j=0;j<3;j++){D q[3]={z[3*k],z[3*k+1],z[3*k+2]};q[j]+=1e-6;G[3*k+j]+=(psi(k,q)-p0)/1e-6;}}}
  return F;}
static D lb(vector<D>&x,int it){int d=x.size();vector<D> G(d),x2(d),G2(d),q(d);D F=f(x,G);deque<pair<vector<D>,vector<D>>> H;for(int t=0;t<it;t++){q=G;vector<D> al(H.size());for(int i=H.size()-1;i>=0;i--){D sy=0,sq=0;for(int j=0;j<d;j++)sy+=H[i].first[j]*H[i].second[j],sq+=H[i].first[j]*q[j];al[i]=sq/sy;for(int j=0;j<d;j++)q[j]-=al[i]*H[i].second[j];}
    if(H.size()){D sy=0,yy=0;for(int j=0;j<d;j++)sy+=H.back().first[j]*H.back().second[j],yy+=H.back().second[j]*H.back().second[j];for(auto&v:q)v*=sy/yy;}else for(auto&v:q)v*=.02;
    for(size_t i=0;i<H.size();i++){D sy=0,yq=0;for(int j=0;j<d;j++)sy+=H[i].first[j]*H[i].second[j],yq+=H[i].second[j]*q[j];for(int j=0;j<d;j++)q[j]+=(al[i]-yq/sy)*H[i].first[j];}
    D gd=0,mx=0;for(int j=0;j<d;j++)gd+=q[j]*G[j],mx=max(mx,fabs(q[j]));if(gd<=0){if(H.empty())break;H.clear();continue;}D a=min(1.,.15/mx),F2=0;int k=0;for(;k<18;k++){for(int j=0;j<d;j++)x2[j]=x[j]-a*q[j];F2=f(x2,G2);if(F2<F-1e-4*a*gd)break;a*=.5;}if(k==18){if(H.empty())break;H.clear();continue;}
    vector<D> s(d),y(d);D sy=0;for(int j=0;j<d;j++)s[j]=x2[j]-x[j],y[j]=G2[j]-G[j],sy+=s[j]*y[j];if(sy>1e-12){H.push_back({s,y});if(H.size()>8)H.pop_front();}D dF=F-F2;x=x2;G=G2;F=F2;if(dF<1e-7)break;}return F;}
int main(int c,char**v){L=atof(v[1]);int m=atoi(v[2]);D T=atof(v[3]);g.seed(atoi(v[4]));MU=c>5?atof(v[5]):0;n=4+m;clock_t t0=clock();D best=9;long st=0;map<int,int> h;
  while((clock()-t0)/(D)CLOCKS_PER_SEC<T){st++;vector<D> z(3*n);D sg=pow(10,-1.5+1.3*U());for(int k=0;k<4;k++){z[3*k]=(k==0?.5:k==1?L-.5:k==2?1.5:L-1.5)+sg*Z()*.4;z[3*k+1]=.5+sg*Z()*.3;z[3*k+2]=sg*Z();}for(int k=4;k<n;k++){z[3*k]=U()*L;z[3*k+1]=.7+1.3*U();z[3*k+2]=U()*1.5708;}
    M=8;w=.08;grid(.08);lb(z,60);M=20;w=.04;grid(.05);D F=lb(z,60);if(F>best+.6)continue;M=80;w=.015;grid(.03);F=lb(z,80);if(F>best+.25)continue;M=150;w=.006;grid(.0125);F=lb(z,100);w=.002;grid(.006);vector<D> G(3*n);F=f(z,G);h[(int)floor(F*20)]++;
    if(F<best){best=F;printf("lin %.4f pot %.3f L %.3f m %d st %ld F %.4f waste %.4f unc %.5f :",lin,pot,L,m,st,F,waste,unc);for(int k=0;k<n;k++)printf(" (%.3f %.3f %.1f)",z[3*k],z[3*k+1],remainder(z[3*k+2]*180/M_PI,90));puts("");fflush(stdout);}}
  printf("starts %ld; ",st);for(auto&a:h)if(a.first<best*20+8)printf("%.2f:%d ",a.first/20.,a.second);puts("");}
