// tree NT OUTDIR CHUNK : exhaustiveness certificate that no even n in [4169, NT) is good.
// Level j (1..8) classes are residues c mod M_j = 2*3*5*...*p_j with c even. A child class c of a live
// node is KILLED by a rule (k,p) if p | M_j is an odd prime, k <= 63 odd with all prime factors | M_j,
// c % p == k*k % p and gcd(k,c) == 1.  Then every n == c (mod M_j) with n >= 4169 > k^2+p has
// gcd(k,n)=1, k^2<n, p | n-k^2, n-k^2 > p, so n is not good.  Live level-8 classes are expanded to
// their members n < NT, each with an individual certificate (k, d): gcd(k,n)=1, k^2<n, d | n-k^2,
// 1 < d < n-k^2.
// Output lines: "C j c k p" (killed class), "L j c" (live class, children follow), "N n k d" (single n).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
static int P[9]={0,3,5,7,11,13,17,19,23};
static u64 M[9]; static u64 NT; static FILE*out; static long lines=0,chunk=0,CH; static char*dir;
static long cntC=0,cntL=0,cntN=0,cntHard=0; static FILE*hard;
static u64 g(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static void emit(const char*s){
  if(lines%CH==0){ if(out)fclose(out); char fn[512]; sprintf(fn,"%s/chunk_%04ld.txt",dir,chunk++); out=fopen(fn,"w"); }
  fputs(s,out); lines++;
}
static int gpfle(int k,int j){ for(int i=j+1;i<=8;i++) if(k%P[i]==0) return 0;
  int r=k; for(int i=1;i<=j;i++) while(r%P[i]==0) r/=P[i]; return r==1; }
static int kill_class(u64 c,int j,int*kk,int*pp){
  for(int k=1;k<=63;k+=2){ if(!gpfle(k,j)) continue; if(g(k,c)!=1) continue;
    for(int i=1;i<=j;i++){ int p=P[i]; if(c%p==(u64)(k*k)%p){*kk=k;*pp=p;return 1;} } }
  return 0;
}
static int SP[200]; static int nsp=0;
static int cert_n(u64 n,u64*kk,u64*dd){
  // fast: k<=63, prime p<=199
  for(u64 k=1;k<=63 && k*k<n;k+=2){ if(g(k,n)!=1) continue; u64 v=n-k*k;
    for(int i=0;i<nsp;i++){ u64 p=SP[i]; if(v%p==0 && v>p){*kk=k;*dd=p;return 1;} } }
  // slow: any odd k, trial division up to 10^5
  for(u64 k=1;k*k<n;k+=2){ if(g(k,n)!=1) continue; u64 v=n-k*k;
    for(u64 d=3;d*d<=v && d<100000;d+=2) if(v%d==0){*kk=k;*dd=d;cntHard++;return 2;} }
  return 0;
}
static void rec(u64 c,int j){ // c is live mod M[j]
  char buf[128];
  if(j==8){
    for(u64 n=c; n<NT; n+=M[8]){ if(n<4169) continue; u64 k,d; int r=cert_n(n,&k,&d);
      if(!r){ fprintf(stderr,"NO CERT %llu\n",(unsigned long long)n); continue; }
      sprintf(buf,"N %llu %llu %llu\n",(unsigned long long)n,(unsigned long long)k,(unsigned long long)d); emit(buf); cntN++;
      if(r==2) fprintf(hard,"%llu %llu %llu\n",(unsigned long long)n,(unsigned long long)k,(unsigned long long)d); }
    return;
  }
  for(u64 t=0;t<(u64)P[j+1];t++){ u64 cc=c+t*M[j]; int k,p;
    if(kill_class(cc,j+1,&k,&p)){ sprintf(buf,"C %d %llu %d %d\n",j+1,(unsigned long long)cc,k,p); emit(buf); cntC++; }
    else { sprintf(buf,"L %d %llu\n",j+1,(unsigned long long)cc); emit(buf); cntL++; rec(cc,j+1); }
  }
}
int main(int argc,char**argv){
  NT=strtoull(argv[1],0,10); dir=argv[2]; CH=atol(argv[3]);
  for(int q=3;q<200;q+=2){int pr=1;for(int d=3;d*d<=q;d+=2)if(q%d==0)pr=0; if(pr)SP[nsp++]=q;}
  M[0]=2; for(int j=1;j<=8;j++) M[j]=M[j-1]*P[j];
  char fn[512]; sprintf(fn,"%s/uncovered_certs.txt",dir); hard=fopen(fn,"w");
  rec(0,0);
  if(out)fclose(out); fclose(hard);
  printf("killed classes %ld, live classes %ld, single-n certs %ld (of which beyond k<=63,p<=199: %ld), lines %ld, chunks %ld\n",cntC,cntL,cntN,cntHard,lines,chunk);
}
