// independent streaming LRAT checker (RUP hints only; deletions honoured). usage: lratchk2 f.cnf f.lrat
#include <bits/stdc++.h>
using namespace std;
static FILE*g;static char buf[1<<22];static size_t bp=0,bn=0;static int gc(){if(bp==bn){bn=fread(buf,1,sizeof buf,g);bp=0;if(!bn)return -1;}return buf[bp++];}
int peekc=-2;int nx(){if(peekc!=-2){int c=peekc;peekc=-2;return c;}return gc();}
bool tok(long&v,bool&d,bool&nl){int c=nx();while(c==' ')c=nx();if(c<0)return false;d=false;nl=false;if(c=='\n'){nl=true;return true;}if(c=='d'){d=true;return true;}bool neg=false;if(c=='-'){neg=true;c=nx();}if(c<'0'||c>'9'){puts("BAD TOKEN");exit(1);}v=0;while(c>='0'&&c<='9'){v=v*10+c-'0';c=nx();}if(neg)v=-v;peekc=c;return true;}
int main(int argc,char**a){ifstream f(a[1]);string s;int nv,nc;f>>s>>s>>nv>>nc;unordered_map<long,vector<int>>C;C.reserve(2*nc);for(int i=1;i<=nc;i++){vector<int>v;int x;bool z=false;while(f>>x){if(!x){z=true;break;}if(abs(x)>nv){puts("BAD LIT");return 1;}v.push_back(x);}if(!z){puts("BAD CNF");return 1;}C[i]=v;}
 g=fopen(a[2],"rb");vector<signed char>val(nv+1,0);long id,v,steps=0;bool d,nl;
 while(tok(v,d,nl)){if(nl)continue;id=v;if(!tok(v,d,nl)){puts("EOF");return 1;}
  if(d){while(tok(v,d,nl)&&!nl&&v)C.erase(v);continue;}
  vector<int>c;while(v){if(labs(v)>nv){puts("BAD LIT");return 1;}c.push_back(v);if(!tok(v,d,nl)||nl){puts("BAD LINE");return 1;}}
  if(C.count(id)){puts("DUPLICATE ID");return 1;}
  vector<int>tr;bool taut=false;for(int l:c){int t=val[abs(l)]*(l>0?1:-1);if(t>0)taut=true;if(!t){val[abs(l)]=l>0?-1:1;tr.push_back(abs(l));}}
  bool ok=taut;while(tok(v,d,nl)&&!nl&&v){if(ok)continue;auto it=C.find(v);if(v<0||it==C.end()){puts("BAD HINT");return 1;}int un=0,k=0;bool sat=false;for(int l:it->second){int t=val[abs(l)]*(l>0?1:-1);if(t==0){if(un!=l)k++;un=l;}else if(t>0)sat=true;}if(sat)continue; /* satisfied hint: skipped, nothing derived */ if(k>1){puts("NOT UNIT");return 1;}if(!k){ok=true;continue;}val[abs(un)]=un>0?1:-1;tr.push_back(abs(un));}
  for(int t:tr)val[t]=0;if(!ok){puts("NO CONFLICT");return 1;}steps++;if(c.empty()){printf("VERIFIED %ld\n",steps);return 0;}C.emplace(id,move(c));}
 puts("NO EMPTY CLAUSE");return 1;}
