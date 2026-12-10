#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using P=array<int,3>;using V=array<int,12>;
using Perm=array<int,12>;
int wt(P p){return p[0]+2*p[1]+3*p[2];}
int count(P p){return p[0]+p[1]+p[2];}
int idx(V v){int code=0;for(int j=0;j<12;j++)code|=v[j]<<(2*j);return code;}
vector<Perm> get_group(){
 vector<Perm> group;
 array<int,3> q{0,1,2};do{
 for(int i=1;i<4;i++)for(int j=1;j<4;j++)if(i!=j)for(int s=0;s<64;s++){
   Perm a;
   for(int n=0;n<12;n++){int c=n/4,k=n%4;int shift=(s>>(2*c))&3;
    a[n]=4*q[c]+(((k&1)?i:0)^((k&2)?j:0)^shift);}
   group.push_back(a);
 }
 }while(next_permutation(q.begin(),q.end()));
 return group;
}
const vector<Perm> G=get_group();map<P,vector<V>> labels, representatives;
const vector<V>& states(P p,bool orbit){
 auto &dict=orbit?representatives:labels;
 if(dict.count(p))return dict[p];
 auto &res=dict[p];
 V v{};int off=12-count(p);for(int l=0;l<3;l++)for(int n=0;n<p[l];n++)v[off++]=l+1;
 if(!orbit){do{res.push_back(v);}while(next_permutation(v.begin(),v.end()));return res;}
 vector<bool> seen(1<<24);
 do{
  if(seen[idx(v)])continue;
  res.push_back(v);
  for(auto const& perm:G){V x{};for(int n=0;n<12;n++)x[perm[n]]=v[n];seen[idx(x)]=true;}
 }while(next_permutation(v.begin(),v.end()));
 return res;
}
int row_bound(P a,P b,P c){
 int result=0;
 for(int i=1;i<=3;i++)if(a[i-1]){
  auto v=c;int k=0;
  for(int j=1;j<=3;j++){int m=b[j-1];for(int l=max(1,7-i-j); l<=3&&m;l++){
    int t=min(m,v[l-1]);v[l-1]-=t;k+=t;m-=t;}}
  result+=k*a[i-1];}
 return result;
}
int absbound(P a,P b,P c){return min({row_bound(a,b,c),row_bound(b,c,a),row_bound(c,a,b)});}
struct Block{int co;P a,b,c;int upper;};
int calc(P a,P b,P c,int threshold,int upper){
 // Place the two smallest label multisets first, up to the common linear
 // output symmetry on A. Then assign C weights by a 12-row integer DP.
 array<P,3> pp{a,b,c};
 auto number=[](P x){long long n=1;int k=12;for(int i:x)for(int j=1;j<=i;j++)n=n*k--/j;return n;};
 sort(pp.begin(),pp.end(),[&](P s,P t){return number(s)<number(t);});a=pp[0];b=pp[1];c=pp[2];
 const int z=(c[0]+1)*(c[1]+1)*(c[2]+1);
 int jump[3]={1,c[0]+1,(c[0]+1)*(c[1]+1)};vector<array<int,3>> pred(z);
 for(int i=0;i<z;i++)for(int j=0;j<3;j++)pred[i][j]=(i/jump[j])%(c[j]+1)>0?i-jump[j]:-1;
 int best=threshold;
 for(auto const& aa:states(a,true))for(auto const& bb:states(b,false)){
  int score[12][3]={};
  for(int k=0;k<12;k++)if(aa[k])for(int l=0;l<12;l++)if(bb[l]&&l/4!=k/4){
   int r=((k+4)^(l+4))-4;
   for(int w=max(1,7-aa[k]-bb[l]);w<=3;w++)score[r][w-1]++;}
  int free=0;
  for(int w=0;w<3;w++)if(c[w]){int s[12];for(int i=0;i<12;i++)s[i]=score[i][w];sort(s,s+12,greater<int>());for(int i=0;i<c[w];i++)free+=s[i];}
  if(free<=best)continue;
  vector<int> dp(z,-10000);dp[0]=0;
  for(int i=0;i<12;i++)for(int k=z-1;k>0;k--)for(int w=0;w<3;w++){
   int h=pred[k][w];if(h>=0)dp[k]=max(dp[k],dp[h]+score[i][w]);}
  best=max(best,dp[z-1]);if(best==upper)return best;
 }
 return best;
}
int main(int argc,char**argv){
 int nmax=argc>1?atoi(argv[1]):25;
 vector<P> ps;for(int a=0;a<=12;a++)for(int b=0;b+a<=12;b++)for(int c=0;a+b+c<=12;c++)if(a+b+c)ps.push_back({a,b,c});
 sort(ps.begin(),ps.end(),[](P a,P b){return wt(a)<wt(b);});
 vector<vector<Block>> blocks(nmax+1);
 for(unsigned i=0;i<ps.size();i++){auto a=ps[i];if(wt(a)*3>nmax)break;
 for(unsigned j=i;j<ps.size();j++){auto b=ps[j];if(wt(a)+2*wt(b)>nmax)break;
 for(unsigned k=j;k<ps.size();k++){auto c=ps[k];int co=wt(a)+wt(b)+wt(c);if(co>nmax)break;
  blocks[co].push_back({co,a,b,c,absbound(a,b,c)});}}}
 int best=0;
 for(int n=0;n<=nmax;n++){
  sort(blocks[n].begin(),blocks[n].end(),[](Block a,Block b){return a.upper>b.upper;});
  int tried=0;
  for(auto const& blk:blocks[n]){if(blk.upper<=best)break;tried++;best=calc(blk.a,blk.b,blk.c,best,blk.upper);}
  cout<<n<<" "<<best<<" "<<tried<<"\n"<<flush;
 }
}
