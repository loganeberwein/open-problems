// evolve words maximizing backward excursion along orbits for shape lam; report states (u,v)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
static u64 s[2]; static inline u64 rn(){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
int K,n; int lam[8];
struct R{int run;ll back;ll shr;string tr;ll neg;double backf;};
R eval(const vector<int>&wd,int samples,bool tr){int L=wd.size();R out{0,0,0,"",0,0};
 for(int rep=0;rep<samples;rep++){u64 t=rn()&((1ULL<<L)-1);int w[20];
   for(int r=0;r<n;r++){int p=r;for(int k=0;k<L;k++)if(t>>k&1){if(p==wd[k])p++;else if(p==wd[k]+1)p--;}w[r]=p;}
   int ord[8];for(int i=0;i<K;i++)ord[i]=i;for(int i=K-1;i>0;i--)swap(ord[i],ord[rn()%(i+1)]);
   unsigned vis=0;int x[8],en[8];bool ok=true;int i=0;
   while(i<K){int p=rn()%n;while(vis>>p&1)p=(p+1)%n;int st=p;do{ if(i>=K){ok=false;break;}int q=ord[i++];x[q]=p;for(int j=0;j<lam[q];j++){if(vis>>p&1){ok=false;break;}vis|=1u<<p;p=w[p];}en[q]=p;}while(ok&&p!=st);if(!ok)break;}
   if(!ok)continue;int sg[8];for(int i=0;i<K;i++)for(int j=0;j<K;j++)if(x[j]==en[i])sg[i]=j;
   int inv=0;for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)inv+=sg[i]>sg[j];if(inv&1)continue;
   auto meet=[&](int r,int&A,int&B){A=B=-1;for(int i=0;i<K;i++){if(x[i]==r)A=i;if(x[i]==r+1)B=i;}return A>=0&&B>=0;};
   auto mv=[&](int r){for(int i=0;i<K;i++){if(x[i]==r)x[i]++;else if(x[i]==r+1)x[i]--;}};
   int k=0,A,B;ll T=0;bool f=false;for(;T<(ll)L*200;T++){if(meet(wd[k],A,B)){f=true;break;}if(t>>k&1)mv(wd[k]);if(++k==L)k=0;}
   if(!f)continue;u64 t0=t;int x0[8];memcpy(x0,x,sizeof x);int k0=k;ll T0=T,steps=0;vector<ll>Ts{T},ls;
   do{int r=wd[k];meet(r,A,B);t^=1ULL<<k;swap(x[A],x[B]);
    do{T--;k=k?k-1:L-1;if(t>>k&1)mv(wd[k]);}while(!meet(wd[k],A,B));ls.push_back(T);
    t^=1ULL<<k;swap(x[A],x[B]);
    do{if(t>>k&1)mv(wd[k]);T++;if(++k==L)k=0;}while(!meet(wd[k],A,B));Ts.push_back(T);
   }while(!(k==k0&&t==t0&&!memcmp(x,x0,sizeof(int)*K))&&++steps<3000);
   if(steps<3000&&T<T0)out.neg++;
   ll mx=-1e18;int cur=0,best=0;ll back=0;int bi=0;for(size_t i=0;i<Ts.size();i++){mx=max(mx,Ts[i]);if(mx-Ts[i]>back){back=mx-Ts[i];}if(i&&Ts[i]<Ts[i-1]){cur++;out.shr++;}else cur=0;if(cur>best){best=cur;bi=i;}}
   if(back>out.back){out.run=best;out.back=back;out.backf=double(back)/L;if(tr){out.tr="";char b[80];for(int i=max(0,bi-best-1);i<=bi+1&&i<(int)ls.size();i++){sprintf(b," (%.2f,%.2f)>(%.2f,.)",i?ls[i-1]*1./L:-99.,Ts[i]*1./L,ls[i]*1./L);out.tr+=b;}}}
 }return out;}
int main(int ac,char**av){s[0]=atoll(av[1])*0x9E3779B97F4A7C15ULL+1;s[1]=88172645463325252ULL^s[0];for(int i=0;i<20;i++)rn();double sec=atof(av[2]);int L0=atoi(av[3]);K=ac-4;for(int i=0;i<K;i++)n+=lam[i]=atoi(av[4+i]);
 clock_t c0=clock();vector<int>best;double bs=-1;R br;ll negs=0;auto sc=[&](R&r){return 1000.*r.backf+log(1.+r.shr);};ll ev=0;
 while(clock()-c0<sec*CLOCKS_PER_SEC){vector<int>c;if(best.empty()||rn()%50==0||bs<=0){c.resize(L0+rn()%6);for(auto&z:c)z=rn()%(n-1);}else{c=best;int m=1+rn()%3;while(m--){int o=rn()%4;if(o==0&&c.size()<40)c.insert(c.begin()+rn()%(c.size()+1),rn()%(n-1));else if(o==1&&c.size()>4)c.erase(c.begin()+rn()%c.size());else if(o==2)c[rn()%c.size()]=rn()%(n-1);else{int i=rn()%c.size();swap(c[i],c[(i+1)%c.size()]);}}}
  R r=eval(c,3000,true);ev++;negs+=r.neg;if(sc(r)>=bs||rn()%400==0&&sc(r)>bs-60){if(sc(r)>bs)br=r;bs=sc(r);best=c;}}
 for(int i=0;i<K;i++)printf("%d ",lam[i]);printf("| evals %lld neg %lld; max run %d back %.2f copies L=%zu\n   %s\n",ev,negs,br.run,br.back*1./best.size(),best.size(),br.tr.c_str());}
