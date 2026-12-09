// Necessary conditions for identifying 96 lifts of a fixed two-plane in two batches.
// Quotient amounts in nine blocks plus six order-four Latin squares.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <climits>
#include <vector>
using namespace std;
int lo[5][5][5],hi[5][5][5];
// A necessary bound for the empty-exterior group. All four locations from
// the common plane need not be read. Allow all possible final ranks s.
using Weights = vector<int>;
int cost(const Weights& w){int n=0;for(int a:w)n+=a;return n;}
bool admissible(int a,int b,int c,int s){
    return a+b+c>=11-s && min(a,3)+min(b,3)+min(c,3)>=7;
}
int matching_bound(const Weights& A,const Weights& B,const Weights& C,int s){
    int total=0;
    for(int a:A){
        int j=static_cast<int>(C.size())-1;
        for(int b:B) if(j>=0 && admissible(a,b,C[j],s)) {
            --j;++total;
        }
    }
    return total;
}
int empty_cap(int total_budget){
    int best=0;
    for(int s=0;s<=4;++s){
        const int budget=total_budget-s;
        vector<Weights> profiles;
        // Counts of distinct queried translations at each positive weight 1..4.
        for(int a=0;a<=12;a++)for(int b=0;a+b<=12;b++)
        for(int c=0;a+b+c<=12;c++)for(int d=0;a+b+c+d<=12;d++){
            if(a+b+c+d==0 || a+2*b+3*c+4*d>budget-2)continue;
            Weights w;
            for(auto [n,k]:array<pair<int,int>,4>{{{a,1},{b,2},{c,3},{d,4}}})
                w.insert(w.end(),n,k);
            profiles.push_back(w);
        }
        sort(profiles.begin(),profiles.end(),[](const auto& x,const auto& y) {
            return pair{cost(x),x}<pair{cost(y),y};
        });
        for(size_t i=0;i<profiles.size();i++){
            const auto& A=profiles[i];if(cost(A)*3>budget)break;
            for(size_t j=i;j<profiles.size();j++){
                const auto& B=profiles[j];if(cost(A)+2*cost(B)>budget)break;
                for(size_t k=j;k<profiles.size();k++){
                    const auto& C=profiles[k];if(cost(A)+cost(B)+cost(C)>budget)break;
                    int u=matching_bound(A,B,C,s);if(u<=best)continue;
                    best=max(best,min({u,matching_bound(B,C,A,s),matching_bound(C,A,B,s)}));
                }
            }
        }
    }
    return best;
}
int perms0[6][3],touch[9][2],other[9][2][2];
void init(){
 for(auto& x:lo)for(auto& y:x)fill(y,y+5,50);
 for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int c=0;c<16;c++){
  int t=0;for(int x=0;x<4;x++)for(int y=0;y<4;y++)t+=((a>>x)&(b>>y)&(c>>(x^y))&1);
  int A=popcount((unsigned)a),B=popcount((unsigned)b),C=popcount((unsigned)c);
  lo[A][B][C]=min(lo[A][B][C],t);hi[A][B][C]=max(hi[A][B][C],t);
 }
 int p[]={0,1,2},j=0,idx[9]={};do{
  for(int i=0;i<3;i++)perms0[j][i]=3*i+p[i];
  for(int i=0;i<3;i++){int b=perms0[j][i],v=idx[b]++;
    touch[b][v]=j;other[b][v][0]=perms0[j][(i+1)%3];other[b][v][1]=perms0[j][(i+2)%3];}
  j++;
 }while(next_permutation(p,p+3));
}
int need(int n,int b,int r){ if(!n)return 1; int s=max(1,7+4*n-b-r); return min(7,r+s)>=7+4*n-b&&s<=4?s:100; }
int solve(int b,int r,int bound){
 int cc[5][33];for(auto&v:cc)fill(v,v+33,100);
 cc[0][0]=0;
 for(int a=0;a<4;a++)for(int n=0;n<=8*a;n++)for(int k=0;k<=8;k++)
     cc[a+1][n+k]=min(cc[a+1][n+k],cc[a][n]+need(k,b,r));
 int best=36;
 array<int,9> a{};
 for(int id=0;id<1953125;id++){
  int n=0; for(int i=0,s=id;i<9;i++,s/=5)n+=(a[i]=s%5);
  if(n>=best)continue;
  if(a[0]+a[1]+a[2]>a[3]+a[4]+a[5]||a[3]+a[4]+a[5]>a[6]+a[7]+a[8])continue;
  if(a[0]+a[3]+a[6]>a[1]+a[4]+a[7]||a[1]+a[4]+a[7]>a[2]+a[5]+a[8])continue;
  int T=0,L[6],H[6],tMin=0,tMax=0;
  for(int pi=0;pi<6;pi++){
   auto [A,B,C]=array{a[perms0[pi][0]],a[perms0[pi][1]],a[perms0[pi][2]]};
   T+=16-4*(A+B+C)+A*B+A*C+B*C;
   tMin+=L[pi]=lo[A][B][C]; tMax+=H[pi]=hi[A][B][C];
  }
  int want=max(tMin,T-bound);
  if(want>tMax)continue;
  // For any distribution, minimize total one-active cost over all possible t.
  // Increasing any t only raises active demands; only assignments with sum=want needed.
  auto run=[&](auto self,int j,int rem)->void{
   if(j==6){
    if(rem)return;
    int cost=0;
    for(int k=0;k<9;k++){
     int N=0;for(int z=0;z<2;z++){
      N+=a[k]*(4-a[other[k][z][0]]-a[other[k][z][1]])+L[touch[k][z]];
     }
     if(N<0||N>8*a[k])throw logic_error("inconsistent Latin square");
     cost+=cc[a[k]][N];
    }
    best=min(best,cost);return;
   }
   int v=L[j];
   for(int t=v;t<=H[j]&&t<=rem;t++){L[j]=t;self(self,j+1,rem-t);}
   L[j]=v;
  };
  run(run,0,want);
 }
 return best;
}
int main(){
 init();
 cout<<"{\"rows\":[";for(int t=11;t<=25;t++) {
       // Set r=0, b=t to give the group all t total useful sign addresses.
       // This relaxation works for every original r with b+r=t.
       int bound=empty_cap(t);
       if(t!=11)cout<<",";
       cout<<"["<<t<<","<<bound<<","<<solve(t,0,bound)<<"]";
   }
   cout<<"],\"quotient_color_profiles\":1953125}\n";
}
