// Recompute the four pi(2^r) used by explicit-tail.md. No network or libraries.
// Classical Lehmer prime counting. All divisions of integers are exact floors.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using I = std::int64_t;
constexpr int limit = 1000000, xmax = 1 << 15, amax = 65;
std::vector<int> primes, small(limit+1), phi_small(xmax*amax);
std::unordered_map<I,I> cache;
I root(I x,int k) {
  I r = static_cast<I>(std::pow(static_cast<long double>(x),1.L/k));
  auto fits=[&](I j) {I n=1; for(int i=0;i<k;++i){if(j && n>x/j)return false; n*=j;}return n<=x;};
  while(!fits(r)) --r;
  while(fits(r+1)) ++r;
  return r;
}
// Count the positive integers <= x indivisible by the first a primes.
I phi(I x,int a) {
  if(!a) return x;
  if(x<xmax && a<amax)return phi_small[a*xmax+x];
  if(x<=1 || x<=primes[a-1])return x==0?0:1;
  if(x<=limit && x/I(primes[a-1])<primes[a-1])return small[x]-a+1;
  return phi(x,a-1)-phi(x/primes[a-1],a-1);
}
I pi(I x) {
  if(x<=limit) return small[x];
  if(auto it=cache.find(x);it!=cache.end())return it->second;
  I a=pi(root(x,4)), b=pi(root(x,2)), c=pi(root(x,3));
  I t=phi(x,a)+(b+a-2)*(b-a+1)/2;
  for(I i=a;i<b;i++) {
    I w=x/primes[i]; t-=pi(w);
    if(i<c) {
      I stop=pi(root(w,2));
      for(I j=i;j<stop;j++)t-=pi(w/primes[j])-j;
    }
  }
  return cache[x]=t;
}
int main() {
  std::vector<bool> prime(limit+1,true);prime[0]=prime[1]=false;
  for(int i=2;i<=limit/i;i++)if(prime[i])for(int j=i*i;j<=limit;j+=i)prime[j]=false;
  for(int i=1;i<=limit;i++){small[i]=small[i-1]+prime[i];if(prime[i])primes.push_back(i);}
  for(int x=0;x<xmax;x++)phi_small[x]=x;
  for(int a=1;a<amax;a++)for(int x=0;x<xmax;x++)
    phi_small[a*xmax+x]=phi_small[(a-1)*xmax+x]-phi_small[(a-1)*xmax+x/primes[a-1]];
  // Independent positive and boundary controls before the four larger counts.
  if(pi(0)!=0 || pi(10000000)!=664579 || pi(100000000)!=5761455 || pi(1000000000)!=50847534)return 1;
  for(int r:{35,37,38,39})std::cout<<r<<" "<<pi(I{1}<<r)<<std::endl;
}
