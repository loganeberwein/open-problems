// independent LRAT (RUP) checker, additions only. usage: lratcheck f.cnf f.lrat
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**a){ifstream f(a[1]);string s;int nv,nc;f>>s>>s>>nv>>nc;vector<vector<int>>C(1);for(int i=0;i<nc;i++){vector<int>v;int x;while(f>>x&&x)v.push_back(x);C.push_back(v);}
 ifstream g(a[2]);string line;vector<signed char>val(nv+1,0);bool done=false;while(getline(g,line)){istringstream L(line);long id;L>>id;if(id!=(long)C.size()){puts("BAD ID");return 1;}vector<int>v,h;int x;while(L>>x&&x)v.push_back(x);while(L>>x&&x)h.push_back(x);
  vector<int>tr;auto set=[&](int l){val[abs(l)]=l>0?1:-1;tr.push_back(abs(l));};for(int l:v)set(-l);bool ok=false;
  for(int i:h){if(i<=0||i>=(int)C.size()){puts("BAD HINT");return 1;}int un=0,cnt=0;bool sat=false;for(int l:C[i]){int t=val[abs(l)]*(l>0?1:-1);if(t==0){un=l;cnt++;}else if(t>0)sat=true;}if(sat||cnt>1){puts("NOT UNIT");return 1;}if(cnt==0){ok=true;break;}set(un);}
  for(int t:tr)val[t]=0;if(!ok){puts("NO CONFLICT");return 1;}if(v.empty())done=true;C.push_back(v);}
 puts(done?"VERIFIED":"NO EMPTY CLAUSE");return !done;}
