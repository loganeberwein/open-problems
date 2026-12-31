// Backward trimming of an LRAT (RUP) proof.  lrattrim f.cnf f.lrat [out.cnf out.lrat [map]]
// prints: raw_steps raw_hints core_clauses trimmed_steps trimmed_hints trimmed_literals
// Each marked step is replayed; only hints that contribute to its conflict are kept.
#include <bits/stdc++.h>
using namespace std;
static FILE*g;static char buf[1<<22];static size_t bp=0,bn=0;static inline int gc(){if(bp==bn){bn=fread(buf,1,sizeof buf,g);bp=0;if(!bn)return -1;}return buf[bp++];}
static int pk=-2;static inline int nx(){if(pk!=-2){int c=pk;pk=-2;return c;}return gc();}
enum{END=0,NUM=1,NL=2,DEL=3};
static int tok(long&v){int c=nx();while(c==' ')c=nx();if(c<0)return END;if(c=='\n')return NL;if(c=='d')return DEL;bool n=false;if(c=='-'){n=true;c=nx();}if(c<'0'||c>'9'){puts("BAD TOKEN");exit(1);}v=0;while(c>='0'&&c<='9'){v=v*10+c-'0';c=nx();}if(n)v=-v;pk=c;return NUM;}
int main(int ac,char**a){int nv,nc;vector<int>L;vector<size_t>P(2,0);
 {g=fopen(a[1],"rb");char s[8];if(fscanf(g,"p %7s %d %d",s,&nv,&nc)!=3)return 1;long v;int i=0;while(i<nc){int t=tok(v);if(t==END){puts("BAD CNF");return 1;}if(t!=NUM)continue;if(v)L.push_back(v);else{P.push_back(L.size());i++;}}fclose(g);bp=bn=0;pk=-2;}
 g=fopen(a[2],"rb");unordered_map<long,int>id;vector<int>H;vector<size_t>Q(1,0);long v;int t,n=nc,emp=0;long rawh=0;
 while(!emp&&(t=tok(v))!=END){if(t==NL)continue;long me=v;t=tok(v);if(t==DEL){while((t=tok(v))==NUM&&v);continue;}size_t l0=L.size();while(t==NUM&&v){L.push_back(v);t=tok(v);}n++;id[me]=n;P.push_back(L.size());while((t=tok(v))==NUM&&v){int k;if(v<=nc)k=v;else{auto it=id.find(v);if(it==id.end()){puts("BAD HINT");return 1;}k=it->second;}H.push_back(k);rawh++;}Q.push_back(H.size());if(L.size()==l0)emp=n;}
 if(!emp){puts("NO EMPTY CLAUSE");return 1;}
 vector<char>mk(n+1,0);mk[emp]=1;vector<signed char>val(nv+1,0);vector<int>rs(nv+1,0);vector<char>need(nv+1,0);vector<int>cnt(n+1,0);long th=0,ts=0,tl=0;
 for(int s=emp;s>nc;s--)if(mk[s]){vector<int>tr;size_t h0=Q[s-nc-1],h1=Q[s-nc];bool taut=false;for(size_t i=P[s];i<P[s+1];i++){int l=L[i];int c=val[abs(l)]*(l>0?1:-1);if(c>0)taut=true;if(!c){val[abs(l)]=l>0?-1:1;rs[abs(l)]=-1;tr.push_back(abs(l));}}
  int conf=-1;if(taut){puts("TAUT");return 1;}
  for(size_t j=h0;j<h1&&conf<0;j++){int c=H[j],un=0,k=0;bool sat=false;for(size_t i=P[c];i<P[c+1];i++){int l=L[i],q=val[abs(l)]*(l>0?1:-1);if(q>0)sat=true;else if(!q&&un!=l){k++;un=l;}}if(sat)continue;if(k>1){puts("NOT UNIT");return 1;}if(!k){conf=j;break;}val[abs(un)]=un>0?1:-1;rs[abs(un)]=(int)(j-h0)+1;tr.push_back(abs(un));}
  if(conf<0){puts("NO CONFLICT");return 1;}
  vector<int>keep;auto use=[&](int c,int self){for(size_t i=P[c];i<P[c+1];i++){int x=abs(L[i]);if(x!=self&&rs[x]>0)need[x]=1;}mk[c]=1;keep.push_back(c);};use(H[conf],0);
  for(int j=(int)tr.size()-1;j>=0;j--){int x=tr[j];if(need[x]&&rs[x]>0)use(H[h0+rs[x]-1],x);need[x]=0;}
  for(int x:tr){val[x]=0;rs[x]=0;}
  reverse(keep.begin(),keep.end());for(size_t j=0;j<keep.size();j++)H[h0+j]=keep[j];cnt[s]=keep.size();th+=keep.size();ts++;tl+=P[s+1]-P[s];}
 long core=0;for(int i=1;i<=nc;i++)core+=mk[i];printf("%d %ld %ld %ld %ld %ld\n",n-nc,rawh,core,ts,th,tl);
 if(ac>4){vector<int>nw(n+1,0);int k=0;FILE*o=fopen(a[3],"w");fprintf(o,"p cnf %d %ld\n",nv,core);FILE*mp=ac>5?fopen(a[5],"w"):0;for(int i=1;i<=nc;i++)if(mk[i]){nw[i]=++k;if(mp)fprintf(mp,"%d\n",i);for(size_t j=P[i];j<P[i+1];j++)fprintf(o,"%d ",L[j]);fprintf(o,"0\n");}fclose(o);if(mp)fclose(mp);o=fopen(a[4],"w");
  vector<int>last(n+1,0);for(int s=nc+1;s<=emp;s++)if(mk[s])for(int j=0;j<cnt[s];j++)last[H[Q[s-nc-1]+j]]=s;vector<vector<int>>dl(emp+1);for(int i=1;i<emp;i++)if(mk[i]&&last[i])dl[last[i]].push_back(i);
  for(int s=nc+1;s<=emp;s++)if(mk[s]){nw[s]=++k;fprintf(o,"%d ",k);for(size_t j=P[s];j<P[s+1];j++)fprintf(o,"%d ",L[j]);fprintf(o,"0 ");for(int j=0;j<cnt[s];j++)fprintf(o,"%d ",nw[H[Q[s-nc-1]+j]]);fprintf(o,"0\n");if(s!=emp&&!dl[s].empty()){fprintf(o,"%d d ",k);for(int d:dl[s])fprintf(o,"%d ",nw[d]);fprintf(o,"0\n");}}fclose(o);}
 return 0;}
