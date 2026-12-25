// random orbit tracer: random word, tangle, configuration; follow (rho,lambda) orbit; record drift
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
static u64 s[2]; static inline u64 rn(){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
int K,n,L; int lam[8]; int wd[64];
int main(int ac,char**av){ // seed trials Lmin Lmax lam...
 s[0]=atoll(av[1])*0x9E3779B97F4A7C15ULL+1;s[1]=88172645463325252ULL^s[0];for(int i=0;i<20;i++)rn();
 ll trials=atoll(av[2]);int a=atoi(av[3]),b=atoi(av[4]);K=ac-5;n=0;for(int i=0;i<K;i++)n+=lam[i]=atoi(av[5+i]);
 ll orb=0,neg=0,cap=0;map<ll,ll>D;ll maxlen=0;double back=0;
 for(ll tr=0;tr<trials;tr++){L=a+rn()%(b-a+1);for(int i=0;i<L;i++)wd[i]=rn()%(n-1);
  for(int rep=0;rep<20;rep++){u64 t=rn()&((L==64)?~0ULL:((1ULL<<L)-1));int w[20];
   for(int r=0;r<n;r++){int p=r;for(int k=0;k<L;k++)if(t>>k&1){if(p==wd[k])p++;else if(p==wd[k]+1)p--;}w[r]=p;}
   // tile cycles by arcs in random order
   int ord[8];for(int i=0;i<K;i++)ord[i]=i;for(int i=K-1;i>0;i--)swap(ord[i],ord[rn()%(i+1)]);
   unsigned vis=0;int x[8],en[8];bool ok=true;int i=0;
   while(i<K){int p=rn()%n;while(vis>>p&1)p=(p+1)%n;int st=p;do{ if(i>=K){ok=false;break;}int q=ord[i++];x[q]=p;for(int j=0;j<lam[q];j++){if(vis>>p&1){ok=false;break;}vis|=1u<<p;p=w[p];}en[q]=p;}while(ok&&p!=st);if(!ok)break;}
   if(!ok)continue;int sg[8];for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(x[j]==en[i])sg[i]=j;
   int inv=0;for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)inv+=sg[i]>sg[j];if(inv&1)continue;
   auto meet=[&](int r,int&A,int&B){A=B=-1;for(int i=0;i<K;i++){if(x[i]==r)A=i;if(x[i]==r+1)B=i;}return A>=0&&B>=0;};
   auto mv=[&](int r){for(int i=0;i<K;i++){if(x[i]==r)x[i]++;else if(x[i]==r+1)x[i]--;}};
   int k=0,A,B;ll T=0;bool f=false;for(;T<(ll)L*400;T++){if(meet(wd[k],A,B)){f=true;break;}if(t>>k&1)mv(wd[k]);if(++k==L)k=0;}
   if(!f)continue;u64 t0=t;int x0[8];memcpy(x0,x,sizeof x);int k0=k;ll T0=T,mn=T,mx=T,steps=0;
   do{int r=wd[k];meet(r,A,B);t^=1ULL<<k;swap(x[A],x[B]);
    do{T--;k=k?k-1:L-1;if(t>>k&1)mv(wd[k]);}while(!meet(wd[k],A,B));
    t^=1ULL<<k;swap(x[A],x[B]);
    do{if(t>>k&1)mv(wd[k]);T++;if(++k==L)k=0;}while(!meet(wd[k],A,B));
    mn=min(mn,T);if(++steps>3000000){cap++;break;}
   }while(!(k==k0&&t==t0&&!memcmp(x,x0,sizeof(int)*K)));
   if(steps>3000000)continue;ll d=(T-T0)/L;orb++;D[d]++;maxlen=max(maxlen,steps);back=max(back,double(T0-mn)/L);
   if(d<0&&neg++<2){printf("NEG d=%lld L=%d word ",d,L);for(int i=0;i<L;i++)printf("%d ",wd[i]+1);printf("t=%llu k=%d x=",t0,k0);for(int i=0;i<K;i++)printf("%d ",x0[i]+1);puts("");}
   break;}}
 for(int i=0;i<K;i++)printf("%d ",lam[i]);printf("| orbits %lld neg %lld capped %lld maxlen %lld maxback %.1f |",orb,neg,cap,maxlen,back);int c=0;for(auto&z:D)if(c++<9)printf(" %lld:%lld",z.first,z.second);puts("");}
