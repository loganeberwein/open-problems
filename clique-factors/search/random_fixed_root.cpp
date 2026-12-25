// random tight graphs; tests: FIXED ROOT claim: if V\S has a proper (k+1,k,..,k) (m-1)-colouring then some v with S+v indep and V\S\v equitable
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef unsigned u32;
int n,k,m; U adj[64]; mt19937_64 rng;
long nodes; 
// colour set W into c classes with capacities cap[] exactly filling
bool rec(U W,int c,U*cls,int*cap){ if(!W) return true; nodes++;
  int bv=-1,bc=99; for(U t=W;t;t&=t-1){int v=__builtin_ctzll(t);int a=0;for(int i=0;i<c;i++) if(cap[i]&&!(adj[v]&cls[i]))a++; if(!a)return false; if(a<bc||(a==bc&&__builtin_popcountll(adj[v]&W)>__builtin_popcountll(adj[bv]&W))){bc=a;bv=v;}}
  set<pair<int,U>> seenEmpty; bool e[2][70]={};
  for(int i=0;i<c;i++) if(cap[i]&&!(adj[bv]&cls[i])){ if(!cls[i]){ if(e[0][cap[i]])continue; e[0][cap[i]]=1;}
    cls[i]|=1ull<<bv;cap[i]--; bool r=rec(W&~(1ull<<bv),c,cls,cap); if(r)return true; cls[i]&=~(1ull<<bv);cap[i]++; }
  return false;}
U out[64];
bool col(U W,int c,int extra){U cls[64]={};int cap[64];for(int i=0;i<c;i++)cap[i]=k;if(extra)cap[0]++; bool r=rec(W,c,cls,cap); if(r)memcpy(out,cls,sizeof(U)*c);return r;}
int main(int ac,char**av){k=atoi(av[1]);m=atoi(av[2]);int T=ac>5?atoi(av[5]):2;long N=atol(av[3]);rng.seed(atol(av[4]));n=k*m; U all=(n==64?~0ull:(1ull<<n)-1);
 long states=0,bad=0,noeq=0,g=0; int shown=0;
 for(long it=0;it<N;it++){ int cap[64];for(int i=0;i<n;i++)cap[i]=m-1; for(int i=0;i<T;i++)cap[i]=max(m,2*m-2-i); if(T>m) return 1;
  memset(adj,0,sizeof adj); auto add=[&](int a,int b){if(a==b||adj[a]>>b&1||!cap[a]||!cap[b])return;adj[a]|=1ull<<b;adj[b]|=1ull<<a;cap[a]--;cap[b]--;};
  // planted cliques of random sizes near m-1..m for structure
  int mode=rng()%4; vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);
  if(mode){int pos=0;while(pos<n){int s=max(2,m-(int)(rng()%3)); if(mode==3)s=1+rng()%m; for(int i=pos;i<min(n,pos+s);i++)for(int j=pos;j<i;j++) if(rng()%10||mode==1)add(p[i],p[j]); pos+=s; if(rng()%4==0)break;}}
  for(int h=0;h<T;h++){ vector<int>q=p; shuffle(q.begin(),q.end(),rng); for(int x:q)add(h,x);} 
  for(int j=0;j<n*n*2;j++)add(rng()%n,rng()%n);
  g++; if(!col(all,m,0)){noeq++; printf("NO EQUITABLE COLOURING\n");}
  // enumerate a few S containing 0, avoiding 1..T-1
  for(int s=0;s<6;s++){U S=1,N=adj[0]; shuffle(p.begin(),p.end(),rng); for(int x:p){ if(__builtin_popcountll(S)==k-1)break; if(x<T)continue; if(!(N>>x&1)){S|=1ull<<x;N|=adj[x];}}
   if(__builtin_popcountll(S)!=k-1)continue; if(!col(all&~S,m-1,1))continue; states++;
   bool ok=false; for(U t=all&~S&~N;t&&!ok;t&=t-1){U v=t&-t; if(col(all&~S&~v,m-1,0))ok=true;}
   if(!ok){bad++; if(shown++<2){ printf("BAD S:");for(int i=0;i<n;i++)if(S>>i&1)printf(" %d",i);puts("");for(int i=0;i<n;i++){printf("%d:",i);for(int j=0;j<n;j++)if(adj[i]>>j&1)printf(" %d",j);puts("");}}}}
 }
 printf("k%d m%d T%d graphs %ld states %ld bad %ld noeq %ld\n",k,m,T,g,states,bad,noeq);}
