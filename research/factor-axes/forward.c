/* Independent forward subset-sum audit. Run: forward factor1 factor2 cap [tie]
 * Full domain. Output: target, outcome (0 exhausted, 1 colouring, 2 cap), nodes.
 * Index uncoloured x by n-x so that the forward sums directly give forbidden colours.
 * Colour names are introduced in order. No equality-of-state pruning.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define MAX 2210
#define WORDS 35
typedef uint64_t Word;
static int n,w,ord[MAX],length,hi; static unsigned char in_order[MAX],colour[MAX];
static Word avail[WORDS],reach[MAX][WORDS],zero[WORDS]={1};
static unsigned long long count,limit;
static void append(int x){if(x>0 && x<n && !in_order[x]){in_order[x]=1;ord[length++]=x;}}
static int search(int depth, int cursor,int used,const Word*R,const Word*G,const Word*B){
 if(++count>limit)return 2;
 if(depth==n-1)return 1;
 int forced=-1;
 for(int i=0;i<w;i++){
  Word a=R[i],b=G[i],c=B[i],u=avail[i];if(u&a&b&c)return 0;
  Word once=u&((a&b)|(a&c)|(b&c));if(once){
   if(hi){if(forced<0)forced=64*i+__builtin_ctzll(once);}
   else forced=64*i+63-__builtin_clzll(once);
  }
 }
 int x;
 if(forced>=0)x=n-forced;
 else {while(cursor<length){int y=n-ord[cursor];if((avail[y>>6]>>(y&63))&1)break;cursor++;}if(cursor==length)abort();x=ord[cursor++];}
 int y=n-x;Word bit=UINT64_C(1)<<(y&63);avail[y>>6]^=bit;
 const Word* old[3]={R,G,B}; int next=used==3?3:used+1;
 for(int j=0;j<next;j++){const Word *v=old[j];if(v[y>>6]&bit)continue;
  Word *new=reach[depth];int ws=x/64,bs=x%64;
  for(int t=0;t<w;t++){int f=t-ws;Word u=f<0?0:(v[f]<<bs);if(bs&&f>0)u|=v[f-1]>>(64-bs);new[t]=v[t]|u;}
  colour[x]=j;int res=search(depth+1,cursor,j==used?used+1:used,j==0?new:R,j==1?new:G,j==2?new:B);
  if(res)return res;
 }
 avail[y>>6]|=bit;return 0;
}
int main(int ac,char**av){if(ac<4||ac>5)return 3;int a=atoi(av[1]),b=atoi(av[2]);if(a<2||a>47||b<2||b>47)return 3;
 n=a*b;w=n/64+1;limit=strtoull(av[3],0,10);hi=ac==5&&atoi(av[4]);if(!limit)return 3;
 for(int i=a;i<n;i+=a)append(i);for(int i=b;i<n;i+=b)append(i);for(int i=1;i<n;i++){append(i);avail[(n-i)>>6]|=UINT64_C(1)<<((n-i)&63);}
 int ans=search(0,0,0,zero,zero,zero);printf("%d %d %llu",n,ans,count);if(ans==1){putchar(' ');for(int i=1;i<n;i++)putchar('0'+colour[i]);}puts("");
}
