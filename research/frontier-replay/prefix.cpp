// Independent exact DFS restricted to [1,m], m<=126, target<=127. First witness retained.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
using U=__uint128_t;using L=uint64_t;unsigned long long nodes;int c[128],n,m;
int low(U v){return L(v)?__builtin_ctzll(L(v)):64+__builtin_ctzll(L(v>>64));}
bool go(U left,U a,U b,U d){nodes++;if(!left)return true;if(left&a&b&d)return false;
 U forced=left&((a&b)|(a&d)|(b&d));int p=low(forced?forced:left);U bit=U(1)<<p;U t=left^bit;
 if(!(a&bit)){c[p]=0;if(go(t,a|(a>>p),b,d))return true;}
 if(b!=a&&!(b&bit)){c[p]=1;if(go(t,a,b|(b>>p),d))return true;}
 if(d!=a&&d!=b&&!(d&bit)){c[p]=2;if(go(t,a,b,d|(d>>p)))return true;}return false;}
int main(){while(scanf("%d%d",&n,&m)==2){if(n>127||m<0||m>=n||n<=0)return 3;U b=U(1)<<n;nodes=0;bool z=go((U(1)<<(m+1))-2,b,b,b);printf("%d %d %d %llu ",n,m,z,nodes);if(z)for(int i=1;i<=m;i++)printf("%d",c[i]);puts("");fflush(stdout);}}
