#include <stdio.h>
#include <stdlib.h>
int main(){long N=100000000;unsigned short*t=calloc(N+1,2);
for(long d=1;d<=N;d++)for(long m=d;m<=N;m+=d)t[m]++;
long best=0;for(long n=2;n<=N;n++){ if(n>1&&(long)t[n-1]+n-1>best)best=t[n-1]+n-1; // best=max_{m<n}
 if(best<=n+2)printf("%ld\n",n);
 if(t[n]+n>best)best=t[n]+n; }
return 0;}
