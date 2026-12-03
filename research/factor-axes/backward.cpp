// Three-colour target sums. Exact search on the complete interval 1..ab-1.
// The per-colour bit t records a subset summing to n-t (including the empty sum).
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>
using U = std::uint64_t;
template<unsigned W> struct Search {
 using Set = std::array<U,W>;
 std::vector<unsigned> order,colour;
 std::vector<Set> frames;
 Set free{}, start{};
 U cap, nodes=0;
 bool has(const Set& s,unsigned x)const{return (s[x/64]>>(x%64))&1;}
 int visit(const Set& a,const Set& b,const Set& c,unsigned d){
  if(++nodes>cap)return 2;
  int forced=-1;
  for(unsigned k=0;k<W;k++){
   const U f=free[k],x=a[k],y=b[k],z=c[k];
   if(f&x&y&z)return 0;
   U t=f&((x&y)|(x&z)|(y&z));
   if(t && forced<0)forced=int(64*k+__builtin_ctzll(t));
  }
  if(d==order.size())return 1;
  unsigned x=forced>=0?unsigned(forced):0;
  if(!x)for(auto p:order)if(has(free,p)){x=p;break;}
  if(!x)std::abort();
  U bit=U{1}<<(x%64);free[x/64]^=bit;
  const Set* old[]={&a,&b,&c};
  for(unsigned i=0;i<3;i++){
   const auto& v=*old[i];
   if(has(v,x) || (i>0 && v==a) || (i>1 && v==b))continue;
   auto& next=frames[d];unsigned ws=x/64,bs=x%64;
   for(unsigned k=0;k<W;k++){
    U shifted=k+ws<W ? v[k+ws]>>bs : 0;
    if(bs && k+ws+1<W)shifted|=v[k+ws+1]<<(64-bs);
    next[k]=v[k]|shifted;
   }
   colour[x]=i;
   int r=visit(i==0?next:a,i==1?next:b,i==2?next:c,d+1);
   if(r)return r;
  }
  free[x/64]|=bit;return 0;
 }
 void run(unsigned a,unsigned b,U limit){
  unsigned n=a*b;cap=limit;colour.resize(n);
  auto add=[&](unsigned x){if(!has(free,x)){free[x/64]|=U{1}<<(x%64);order.push_back(x);}};
  for(auto step:{a,b,1u})for(unsigned x=step;x<n;x+=step)add(x);
  frames.resize(n);start[n/64]=U{1}<<(n%64);
  int r=visit(start,start,start,0);std::cout<<n<<' '<<r<<' '<<nodes;
  if(r==1){std::cout<<' ';for(unsigned x=1;x<n;x++)std::cout<<colour[x];}
  std::cout<<'\n';
 }
};
bool num(std::string_view s,U& x){auto v=std::from_chars(s.data(),s.data()+s.size(),x);return v.ec==std::errc{} && v.ptr==s.data()+s.size();}
int main(int ac,char**av){
 U a,b,cap;if(ac!=4||!num(av[1],a)||!num(av[2],b)||!num(av[3],cap)||a<2||b<2||a>47||b>47||cap==0||cap==UINT64_MAX)return 3;
 #define RUN(w) if(a*b<64*w){Search<w>().run(a,b,cap);return 0;}
 RUN(1) RUN(2) RUN(4) RUN(8) RUN(12) RUN(16) RUN(24) RUN(35)
}
