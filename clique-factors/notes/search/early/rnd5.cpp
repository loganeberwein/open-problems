// random test of the rooted statement, m=5: random state on 3r+1 vertices, saturated degrees; search v in Z with H-v equitably 3-colourable
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int r,n; u adj[64]; long cnt;
bool eq(u X,int left){ if(!left) return true; int v=-1,b=-1; for(u t=X;t;t&=t-1){int a=__builtin_ctzll(t);int d=__builtin_popcountll(adj[a]&X);if(d>b)b=d,v=a;}
 function<bool(u,u,int)> ext=[&](u C,u L,int s)->bool{ if(++cnt>3000000) return false; if(s==r) return eq(X&~C,left-1);
  while(__builtin_popcountll(L)>=r-s){ int best=-1,bd=-1; for(u t=L;t;t&=t-1){int a=__builtin_ctzll(t),d=__builtin_popcountll(adj[a]&X);if(d>bd)bd=d,best=a;}
   L&=~(1ull<<best); if(ext(C|1ull<<best,L&~adj[best],s+1)) return true; } return false;};
 return ext(1ull<<v,X&~adj[v]&~(1ull<<v),1);}
int main(int c,char**a){ r=atoi(a[1]);long T=atol(a[2]);mt19937 g(atoi(a[3]));n=4*r+1;long bad=0,unk=0;
 for(long t=0;t<T;t++){ int col[64],bd[64];bool Z[64];
  for(int v=0;v<n;v++){col[v]=v<=r?0:v<=2*r?1:v<=3*r?2:3;bd[v]=3;Z[v]=0;adj[v]=0;}
  int nz=1+g()%(1+g()%4); for(int i=0;i<nz;i++){int v=i?g()%(3*r)+r+1:r+1+g()%r;Z[v]=1;}
  int h[2];do{for(int&i:h)i=g()%n;}while(h[0]==h[1]); bd[h[0]]=6;bd[h[1]]=5;
  for(int v=0;v<n;v++)if(Z[v])bd[v]++;
  // plant some triangles/pairs to approach the tight structure, then fill randomly
  vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(col[i]!=col[j])E.push_back({i,j});shuffle(E.begin(),E.end(),g);
  auto add=[&](int i,int j){if(!(adj[i]>>j&1)&&bd[i]>0&&bd[j]>0){adj[i]|=1ull<<j;adj[j]|=1ull<<i;bd[i]--;bd[j]--;}};
  int p=g()%3; if(p) for(int i=0;i<r;i++) if(g()%4<(unsigned)p){ int x=g()%(r+1),y=r+1+g()%r,z=2*r+1+g()%r,w=3*r+1+g()%r; add(x,y);add(y,z);add(x,z);if(g()%2){add(w,x);add(w,y);add(w,z);}}
  for(auto&e:E)add(e.first,e.second);
  bool ok=false,u_=false;for(int v=0;v<n&&!ok;v++)if(Z[v]){if(col[v]==0){ok=true;break;}cnt=0;if(eq(((1ull<<n)-1)&~(1ull<<v),4))ok=true;else if(cnt>3000000)u_=true;}
  if(!ok){if(u_)unk++;else bad++;}}
 printf("r=%d tests=%ld counterexamples=%ld undecided=%ld\n",r,T,bad,unk);}
