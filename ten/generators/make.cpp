// Optional witness search for the three-inner-square branch.
// Floating-point evaluations steer the search. Every result is rechecked
// as integer arithmetic in the Lean kernel, with theorems over real angles.
#include <cstdint>
#include <fstream>
#include <array>
#include <cmath>
#include <vector>
#include <tuple>
#include <map>
#include <set>
#include <deque>
#include <unordered_map>
#include <algorithm>
#include <iostream>
#include <cassert>
using namespace std;
using I=long long;
using J=__int128;
using Mask=uint64_t;
constexpr int K=100000,M=100000000,half=50000,A=32,Q=90*A,T=4*Q;
constexpr I D=I(K)*M;
const double pi=acos(-1),rr=sqrt(1+sqrt(.5)),wall=sqrt(4.25)-1;
int sl[Q+1],sh[Q+1],cl[Q+1],ch[Q+1];
constexpr int slope=25,slack=8,pad=20;
I minform(int x,int y,int t){return I(x)*(x<0?ch:cl)[t]+I(y)*(y<0?sh:sl)[t];}
I maxform(int x,int y,int t){return -minform(-x,-y,t);}
bool form(int x,int y,int z,int t){
 if(x>=z||maxform(x,y,t)>=I(z)*M)return false;
 return x<=0||y<=0||I(x)*sh[t]<=I(y)*cl[t]||(z>=0&&I(x)*x+I(y)*y<I(z)*z);
}
bool wallExcl(I h,int d){
 if(h > 106156LL*M || d>Q)return true;
 I t=(d<=Q*3/4 ? 130657LL*ch[d+Q/4] : -130656LL*sl[d-Q*3/4]);
 return h>t || (h>=89600LL*M && J(h+D)*(h+D)>J(2793)*(D/1000)*D+J(t)*t);
}
double maxwidth(double h) {
 if(h>wall)return -1000;
 return (h<=(4.5-rr*rr-1)/2?acos(h/rr):asin(sqrt(max(0.,4.5-(1+h)*(1+h)))/rr))*180/pi-22.5;
}
int pivot(int a,int b){
 for(int z:{50000,56160,43840})if(a<z&&z<b)return z;
 return (a+b)/2;
}
using B=array<int,4>;
// Box coordinates use a common denominator of 100000. A proposed angular
// exclusion is retained only if every slab passes the fixed-point test.
struct Box {
 int a,b,c,d,l,u;
 B lo,hi;
 int children[4]={-2,-2,-2,-2};
 vector<array<int,3>> cover;
 Box(int a,int b,int c,int d):a(a),b(b),c(c),d(d),lo{a,b,-c,-d},hi{c,d,-a,-b}{
  auto phase = [](int x,int y){ return clamp(Q/2.+(y-x)*double(A*slope)/K,35.*A,55.*A); };
  int phlo=int(floor(phase(c,b))), phhi=int(ceil(phase(a,d)));
  l=u=Q/2;
  double ca=atan2(b+half,a+half)*180/pi;
  double right=-45,left=135;
  for(int k=-2;k<=2;k++){
   int x=lo[k&3]+half,y=lo[(k+1)&3]+half;
   for(int j=(k==-2 ? Q/2:0);j<=(k==2 ? Q/2 : Q);j+=8){
    double h=double(minform(x,y,j))/D,w=maxwidth(h),t=90*k+j/double(A);
    if(w<0)continue;
    if(t>ca)left=min(left,t-w); else right=max(right,t+w);
   }
  }
  for(int p=slack;p<=128;p=p+p/2+1){
   l=int(ceil(right*A))+p;u=int(floor(left*A))-p;
   if(u<=phhi || l>phlo)break;
   bool ok=true;
   cover.clear();
   for(int k=-2;k<=2&&ok;k++){
    int start=(k==-2?Q/2:0),stop=(k==2?Q/2:Q);
    int x=lo[k&3]+half,y=lo[(k+1)&3]+half;
    auto works=[&](int t){
     int dist=max({0,l-k*Q-t,k*Q+start-u});
     I H=(x>=0 || y>=0 ? min(minform(x,y,start),minform(x,y,t)) :
       I(x)*ch[start]+I(y)*sh[t]);
     return wallExcl(H,dist);
    };
    while(start<stop){
     int L=start,R=stop+1;
     while(L+1<R){
      int m=(L+R)/2;
      if(works(m))L=m;else R=m;
     }
     if(L==start){ok=false;break;}
     cover.push_back({k,start,L});
     start=L;
    }
   }
   if(ok)return;
  }
  cover.clear();l=phhi;u=phlo;
 }
 int split(int k);
};
deque<Box> boxes;
map<B,int> ids;
int make(int a,int b,int c,int d){

 B key{a,b,c,d};
 auto [it,fresh]=ids.emplace(key,int(boxes.size()));
 if(fresh)boxes.emplace_back(a,b,c,d);
 return it->second;
}
int Box::split(int j){
 if(children[j]!=-2)return children[j];
 int x=pivot(a,c),y=pivot(b,d);
 if((j<2&&x==a)||(j>=2&&y==b))return -2;
 return children[j]=make(j==1?x:a,j==3?y:b,j==0?x:c,j==2?y:d);
}
// Find a lower bound for the relative angle of two local frames by ruling
// out all eight separating axes, one quadrant at a time.
int P(const Box&x,const Box&y){
 for(int z=0;z<4;z++){
  auto ok=[&](int t){
   for(int k=0;k<4;k++){
    if(!form(y.hi[(k-z)&3]-half,y.hi[(k-z-1)&3]-half,half+x.lo[k],t))return false;
    if(!form(x.hi[(k+z)&3]-half,x.hi[(k+z+1)&3]-half,half+y.lo[k],t))return false;
   }
   return true;
  };
  if(ok(Q))continue;
  int l=0,u=Q;
  while(l+1<u){
   int m=(l+u)/2;
   if(ok(m))l=m;else u=m;
  }
  return l+Q*z;
 }
 return T;
}
struct Edge{int p,t; int operator[](int m)const{return m?max(p,m*(Q/2)+t):p;}};
unordered_map<Mask,Edge> cache;
Edge get(int a,int b){
 Mask key=(Mask(a)<<32)|b;
 if(auto it=cache.find(key);it!=cache.end())return it->second;
 const auto&x=boxes[a];const auto&y=boxes[b];
 return cache[key]={P(x,y),x.u-y.l-Q/2};
}
using Trip=array<int,3>;
vector<Trip> patterns;
struct Status { Mask mask; double cost; };
Status chk(Trip z, Mask mask){
 auto [i,j,k]=z;
 for(int z0 : z){
  const auto &bx=boxes[z0];
  if(I(bx.a)*bx.a+I(bx.b)*bx.b>=I(K)*K)return {0,0};
 }
 auto ab=get(i,j),bc=get(j,k),ca=get(k,i);
 if(ab.p+bc.p+ca.p>T)return {0,0};
 auto ba=get(j,i),cb=get(k,j),ac=get(i,k);
 Mask good=0;double score=0;
 while(mask){
  int bit=__builtin_ctzll(mask);
  mask&=mask-1;
  auto [a,b,c]=patterns[bit];
  int u=ab[a],v=bc[b],w=ca[c],U=ba[7-a],V=cb[7-b],W=ac[7-c];
  int worst=min({T-u-v-w,2*T-U-V-W,T-u-U,T-v-V,T-w-W});
  if(worst<0)continue;
  good|=Mask(1)<<bit;
  score+=worst+pad*A;
 }
 return {good,score};
}
struct Node {Trip z;Mask mask;int split,left,right;};
vector<Node> nodes;
map<pair<Trip,Mask>,int> nq;
int dfs(Trip z,Mask mask,int depth=0){
 auto [it,fresh]=nq.emplace(make_pair(z,mask),int(nodes.size()));
 if(!fresh)return it->second;
 int n=nodes.size();if(n>=200000)exit(77);
 nodes.push_back({z,mask,-1,-1,-1});
 Status now=chk(z,mask);
 if(!now.mask)return n;
 double best=1e80;
 int dir=-1;
 for(int d=0;d<6;d++){
  int i=d/2, j=d%2;
  auto &bx=boxes[z[i]];
  int w=j==0?bx.c-bx.a:bx.d-bx.b;
  if(w<=1)continue;
  Trip u=z,v=z;
  u[i]=bx.split(2*j);v[i]=bx.split(2*j+1);
  auto a=chk(u,now.mask),b=chk(v,now.mask);
  double cost=a.cost+b.cost;
  cost*=pow(80657./w,0.2);
  if(cost<best)best=cost,dir=d;
 }
 if(dir<0||depth>=80){
   cerr<<"stuck depth "<<depth<<" mask "<<now.mask<<endl;
   for(int i:z){auto&x=boxes[i];cerr<<x.a<<" "<<x.b<<" "<<x.c<<" "<<x.d<<" "<<x.l<<" "<<x.u<<endl;}
   exit(88);
 }
 int i=dir/2,j=dir%2;
 Trip u=z,v=z;u[i]=boxes[z[i]].split(2*j);v[i]=boxes[z[i]].split(2*j+1);
 int l=dfs(u,now.mask,depth+1),r=dfs(v,now.mask,depth+1);
 nodes[n]={z,mask,dir,l,r};
 return n;
}
int main(){
 for(int t=0;t<=Q;t++){
  double s=sin(pi/2*t/Q);
  sl[t]=max(0,int(floor(s*M))-3);sh[t]=min(M,int(ceil(s*M))+3);
  if(!t)sh[t]=0;
  if(t==Q)sl[t]=M;
 }
 for(int t=0;t<=Q;t++)cl[t]=sl[Q-t],ch[t]=sh[Q-t];
 for(int i=0;i<=7;i++)for(int j=0;j<=7-i;j++)if(i<=j&&i<7-i-j)patterns.push_back({i,j,7-i-j});
 make(0,0,80657,80657);
 for(size_t i=0;i<patterns.size();i++){
  auto p=patterns[i];int b=nodes.size();
  dfs({0,0,0},Mask(1)<<i);
  cerr<<p[0]<<p[1]<<p[2]<<" "<<(nodes.size()-b)<<endl;
 }
 set<int> b;set<pair<int,int>> e;
 int total=0,terms=0;
 set<int> windows;
 set<pair<int,int>> pairs;
 map<int,int> dist;
 auto uses=[&](int i,int j,int m){
  auto edge=get(i,j);
  if(m&&edge[m]>edge.p){windows.insert(i);windows.insert(j);}else pairs.emplace(i,j);
 };
 for(auto &n:nodes){
  for(auto z:n.z)if(z>=0)b.insert(z);
  if(*min_element(n.z.begin(),n.z.end())<0)continue;
  bool bad=false;
  for(int z0 : n.z){const auto &bx=boxes[z0];bad|=I(bx.a)*bx.a+I(bx.b)*bx.b>=I(K)*K;}
  if(bad)continue;
  if(n.split<0){
   terms++;
   auto [i,j,k]=n.z;
   auto [a,h,c]=patterns[__builtin_ctzll(n.mask)];
   int u=get(i,j)[a],v=get(j,k)[h],w=get(k,i)[c],U=get(j,i)[7-a],V=get(k,j)[7-h],W=get(i,k)[7-c];
   if(u+U>T){uses(i,j,a);uses(j,i,7-a);}
   else if(v+V>T){uses(j,k,h);uses(k,j,7-h);}
   else if(w+W>T){uses(k,i,c);uses(i,k,7-c);}
   else if(u+v+w>T){uses(i,j,a);uses(j,k,h);uses(k,i,c);}
   else{if(U+V+W<=2*T)return 2;uses(j,i,7-a);uses(k,j,7-h);uses(i,k,7-c);}
  }
  for(auto i:n.z)for(auto j:n.z)if(i!=j)e.emplace(i,j);
  total+=__builtin_popcountll(n.mask);
 }
 int totalcut=0;for(int i:windows)totalcut+=boxes[i].cover.size();
 for(auto [i,j]:pairs)dist[get(i,j).p/Q]++;
 cerr<<"window "<<windows.size()<<" cuts "<<totalcut<<" pairs "<<pairs.size()<<" dist";
 for(auto [p,n]:dist)cerr<<" "<<p<<"="<<n;
 cerr<<endl;
 int cuts=0; for(int i:b)cuts+=boxes[i].cover.size();
 cout<<"slack "<<slack<<" pad "<<pad<<": "<<nodes.size()<<" nodes "<<terms<<" terms "<<total<<" patterns "<<b.size()<<" boxes "<<cuts<<" slabs "<<e.size()<<" pairs (raw "<<boxes.size()<<" "<<cache.size()<<")"<<endl;

 map<int,int> ids;
 ofstream fb("cells.txt"), fe("edges.txt"), fn("tree.txt");
 if(!fb || !fe || !fn)return 3;
 int maxlen=0,maxpiece=0;
 for(int i:b){
  ids[i]=int(ids.size());
  const auto &x=boxes[i];
  bool active=windows.count(i);
  fb<<x.a<<' '<<x.b<<' '<<x.c<<' '<<x.d<<' '<<(active?x.l:1760)<<' '<<(active?x.u:1120);
  if(active){
   maxlen=max(maxlen,int(x.cover.size()));
   for(int k=-2;k<=2;k++){
    int n=0;
    for(auto c:x.cover)if(c[0]==k)fb<<' '<<c[2],n++;
    maxpiece=max(maxpiece,n);
   }
  }
  fb<<'\n';
 }
 cerr<<"maxlen "<<maxlen<<" maxpiece "<<maxpiece<<endl;
 for(auto [i,j]:pairs)fe<<ids[i]<<' '<<ids[j]<<' '<<get(i,j).p<<'\n';
 for(auto &n:nodes){
  auto a=patterns[__builtin_ctzll(n.mask)];
  fn<<ids[n.z[0]]<<' '<<ids[n.z[1]]<<' '<<ids[n.z[2]]<<' '<<a[0]<<' '<<a[1]<<' '<<a[2]<<' '<<n.split<<' '<<n.left<<' '<<n.right<<'\n';
 }
 fb.close(); fe.close(); fn.close();
 if(!fb || !fe || !fn)return 4;
}
