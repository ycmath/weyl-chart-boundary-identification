#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <climits>
#include <iostream>
#include <vector>
using namespace std;
using Mask = unsigned;
constexpr int inf=1000;
int pc(Mask x){return __builtin_popcount(x);}
int rank_top(Mask xs){
  int piv[11]={}, k=0;
  for(int x=0;x<16;x++)if(xs>>x&1){
    int f=1+2*x, i=5;
    for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,i++)
      if((x>>a & x>>b)&1) f+=1<<i;
    for(int j=10;j>=0;j--)if(f>>j&1){
      if(piv[j])f^=piv[j];else{piv[j]=f;k++;break;}
    }
  }
  return k;
}
int full[65536];
struct Flat {
  Mask block;
  vector<Mask> switches;
  array<int,17> cost;
};
struct Direction{
  vector<Flat> flat;
  vector<Mask> halves;
  // Each off-diagonal first-input set of cardinality <=4 and its quotient-affine span.
  vector<pair<Mask,int>> first[5];
};
Direction setup(int v){
  Direction a;
  for(int w=0;w<16;w++)if(!(__builtin_parity(w&v))) for(int t=0;t<2;t++){
    Mask m=0;
    for(int x=0;x<16;x++) if(__builtin_parity(x&w)^t) m|=1u<<x;
    a.halves.push_back(m);
  }
  for(Mask x=0;x<65536;x++){
    int e=pc(x);if(e>4)continue;
    vector<Mask> switches;
    Mask block=65535;
    for(auto p:a.halves)if(!(x&p)){switches.push_back(p);block&=~p;}
    auto it=find_if(a.flat.begin(),a.flat.end(),[&](auto &t){return t.block==block;});
    int i=it-a.flat.begin();
    if(it==a.flat.end())a.flat.push_back({block,switches,{}});
    a.first[e].emplace_back(x,i);
  }
  assert(a.flat.size()==52);
  return a;
}
void fill_cost(Direction &a,int d,Mask D){
  for(auto &f:a.flat){
    Mask rest=(~f.block)&65535;
    int best=17;
    for(Mask u=rest;;u=(u-1)&rest){
      if(pc(u)<best){
        bool good=true;
        for(auto p:f.switches) if(!full[((D&~p)|(u&p))]){
          good=false;break;
        }
        if(good)best=pc(u);
      }
      if(!u)break;
    }
    f.cost[d]=best;
  }
}
using Table=array<array<int,17>,17>;
int main(){
  for(int x=0;x<65536;x++)full[x]=(rank_top(x)==11);
  vector<Direction> dirs;
  for(int v=1;v<=15;v++)dirs.push_back(setup(v));
  int maxp=75,maxh=4;
  const int missing[5]={0,1,2,4,8};
  array<Mask,17> D{};
  for(int d=11;d<=16;d++){
    D[d]=65535;
    for(int j=0;j<16-d;j++)D[d]^=1u<<missing[j];
    assert(full[D[d]]);
    for(auto &a:dirs)fill_cost(a,d,D[d]);
  }
  // A valid minimum graph meets each switch at least h times.  For each H,
  // aggregate all e<=4 first sets satisfying those inequalities. For e>=5,
  // safely relax by allowing zero additional probes.
  cout<<"[";
  bool first=true;
  for(int h=0;h<=maxh;h++){
    int best[76],bestd[76],bestH[76];
    fill(best,best+76,inf);
    for(Mask H=0;H<65536;H++)if(pc(H)==h){
      vector<Table> costs(15);
      for(int v=0;v<15;v++){
        auto &a=dirs[v];auto &tab=costs[v];
        for(auto &row:tab)row.fill(inf);
        for(int e=h;e<=4;e++){
          vector<bool> valid(a.flat.size());
          for(auto [x,i]:a.first[e]){
            if(valid[i] || (H&~a.flat[i].block))continue;
            bool good=true;
            for(auto p:a.halves)if(pc(x&p)<pc(H&p)){good=false;break;}
            if(good)valid[i]=true;
          }
          for(int d=11;d<=16;d++)for(unsigned i=0;i<a.flat.size();i++)
            if(valid[i]) tab[d][e]=min(tab[d][e],a.flat[i].cost[d]);
        }
      }
      for(int d=11;d<=16;d++)if(!(H&~D[d])){
        int dp[76],next[76];fill(dp,dp+76,inf);dp[0]=0;
        for(auto &tab:costs){
          fill(next,next+76,inf);
          for(int p=0;p<=maxp-h;p++)if(dp[p]<inf)
            for(int e=h;e<=16 && p+e<=maxp-h;e++)
              next[p+e]=min(next[p+e],dp[p]+(e>=5?0:tab[d][e]));
          copy(next,next+76,dp);
        }
        for(int p=h;p<=maxp;p++){
          int loss=p-h+d+dp[p-h];
          if(loss<best[p]){best[p]=loss;bestd[p]=d;bestH[p]=H;}
        }
      }
    }
    for(int p=50;p<=maxp;p++)if(best[p]<inf && h<=p/16){
      if(!first)cout<<",\n";first=false;
      cout<<"{\"p\":"<<p<<",\"h\":"<<h<<",\"lower\":"<<best[p]
          <<",\"d\":"<<bestd[p]<<",\"H\":"<<bestH[p]<<"}";
    }
  }
  cout<<"]\n";
}
