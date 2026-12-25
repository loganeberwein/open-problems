// For random odd configurations with a gap (l,T]: toggle T, test whether new left end l' > l (a "shrink"). Reports count and size of shrink in copies.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
static u64 s[2]; static inline u64 rn(){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
int K,n,L; int lam[8]; int wd[64];
int main(int ac,char**av){
 s[0]=atoll(av[1])*0x9E3779B97F4A7C15ULL+1;s[1]=88172645463325252ULL^s[0];for(int i=0;i<20;i++)rn();
 double sec=atof(av[2]);int a=atoi(av[3]),b=atoi(av[4]);K=ac-5;n=0;for(int i=0;i<K;i++)n+=lam[i]=atoi(av[5+i]);
 ll tests=0,bad=0;clock_t c0=clock();
 while((clock()-c0)<sec*CLOCKS_PER_SEC){L=a+rn()%(b-a+1);for(int i=0;i<L;i++)wd[i]=rn()%(n-1);
  for(int rep=0;rep<40;rep++){u64 t=rn()&((1ULL<<L)-1);int w[20];
   for(int r=0;r<n;r++){int p=r;for(int k=0;k<L;k++)if(t>>k&1){if(p==wd[k])p++;else if(p==wd[k]+1)p--;}w[r]=p;}
   int ord[8];for(int i=0;i<K;i++)ord[i]=i;for(int i=K-1;i>0;i--)swap(ord[i],ord[rn()%(i+1)]);
   unsigned vis=0;int x[8],en[8];bool ok=true;int i=0;
   while(i<K){int p=rn()%n;while(vis>>p&1)p=(p+1)%n;int st=p;do{ if(i>=K){ok=false;break;}int q=ord[i++];x[q]=p;for(int j=0;j<lam[q];j++){if(vis>>p&1){ok=false;break;}vis|=1u<<p;p=w[p];}en[q]=p;}while(ok&&p!=st);if(!ok)break;}
   if(!ok)continue;int sg[8];for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(x[j]==en[i])sg[i]=j;
   int inv=0;for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)inv+=sg[i]>sg[j];if(!(inv&1))continue;
   auto meet=[&](int r,int&A,int&B){A=B=-1;for(int i=0;i<K;i++){if(x[i]==r)A=i;if(x[i]==r+1)B=i;}return A>=0&&B>=0;};
   auto mv=[&](int r){for(int i=0;i<K;i++){if(x[i]==r)x[i]++;else if(x[i]==r+1)x[i]--;}};
   int k=0,A,B;ll T=0;while(!meet(wd[k],A,B)){if(t>>k&1)mv(wd[k]);T++;if(++k==L)k=0;}
   // for every gap in this config over up to 6 gaps
   for(int g=0;g<6;g++){int sv[8],svk=k;memcpy(sv,x,sizeof x);
     auto left=[&](){ll d=0;do{d++;k=k?k-1:L-1;if(t>>k&1)mv(wd[k]);}while(!meet(wd[k],A,B));return d;};
     ll d=left();k=svk;memcpy(x,sv,sizeof x);meet(wd[k],A,B);t^=1ULL<<k;swap(x[A],x[B]);ll d2=left();t^=1ULL<<svk;k=svk;memcpy(x,sv,sizeof x);
     tests++;if(d2<d){if(!bad){printf("ex L=%d w=",L);for(int i=0;i<L;i++)printf("%d ",wd[i]+1);printf("gap %.2f->%.2f; ",double(d)/L,double(d2)/L);}bad++;}
     do{if(t>>k&1)mv(wd[k]);if(++k==L)k=0;}while(!meet(wd[k],A,B));}
  }}
 for(int i=0;i<K;i++)printf("%d ",lam[i]);printf("| tests %lld shrinks %lld\n",tests,bad);}
