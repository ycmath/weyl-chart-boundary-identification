// First probes outside a known affine 2-plane. Counts lower-bound every board.
// Canonical labels 4..15, split in three 4-element cosets modulo {0,1,2,3}.
// Compile: g++ -O3 -std=c++17 local_plane.cpp -o /tmp/local_plane
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <functional>
using namespace std;
constexpr int count_mask=4096;
using Perm=array<int,12>;
int weight(int m){return __builtin_popcount((unsigned)m);}
int transform(int m,const Perm& p){
    int r=0;
    while(m){int i=__builtin_ctz((unsigned)m);r|=1<<p[i];m&=m-1;}
    return r;
}
struct Action {Perm left,right;};
vector<Action> actions(){
    vector<Action> g;
    for(int a=1;a<4;++a)for(int b=1;b<4;++b)if(a!=b)
    for(int c=4;c<16;++c)for(int d=4;d<16;++d)if(c/4!=d/4)
    for(int u=0;u<4;++u)for(int v=0;v<4;++v){
        Action op;
        for(int x=4;x<16;++x){
            int y=((x&1)?a:0)^((x&2)?b:0)^((x&4)?c:0)^((x&8)?d:0);
            op.left[x-4]=(y^u)-4;op.right[x-4]=(y^v)-4;
        }
        g.push_back(op);
    }
    return g;
}
// For two zero-label masks X,Y, each entry gives the number of completions
// of the third label whose other labels are both zero.
using Counts=array<uint8_t,12>;
Counts marginal(int X,int Y){
    Counts result{};
    for(int a=4;a<16;++a)if(X&(1<<(a-4)))for(int b=4;b<16;++b)
        if((Y&(1<<(b-4)))&&a/4!=b/4)++result[(a^b)-4];
    return result;
}

// 0-1-2 deficits q_v=3-w_v.  A surviving edge requires sum q<=2.
// First enumerate the deficits on two small parts; all optimal deficits in the
// third part are then independent. Early success is enough for necessity.
bool feasible(int A,int B,int C,int limit){
    vector<array<int,3>> edges;
    int cnt[3][12]={};
    for(int i=0;i<12;i++)if(A>>i&1)
      for(int j=0;j<12;j++)if((B>>j&1)&&i/4!=j/4){
        int k=((i+4)^(j+4))-4;
        if(C>>k&1){edges.push_back({i,j,k});++cnt[0][i];++cnt[1][j];++cnt[2][k];}}
    if(edges.empty())return true;
    int l[3]={};for(int a=0;a<3;a++)for(int i=0;i<12;i++)l[a]+=(cnt[a][i]>0);
    array<int,3> ord{0,1,2};sort(ord.begin(),ord.end(),[&](int a,int b){return l[a]<l[b];});
    // Prefer assignments on high-multiplicity vertices early.
    vector<pair<int,int>> vars;
    for(int z=0;z<2;z++){int a=ord[z];for(int i=0;i<12;i++)if(cnt[a][i])vars.push_back({a,i});}
    sort(vars.begin(),vars.end(),[&](auto a,auto b){return cnt[a.first][a.second]>cnt[b.first][b.second];});
    int target=3*(l[0]+l[1]+l[2])-limit,q[3][12]={};
    function<bool(int,int)> dfs=[&](int idx,int done){
        int last[12]={};for(int i=0;i<12;i++)if(cnt[ord[2]][i])last[i]=2;
        for(auto e:edges){int rem=2-q[ord[0]][e[ord[0]]]-q[ord[1]][e[ord[1]]];
            if(rem<0)return false;int i=e[ord[2]];last[i]=min(last[i],rem);}
        int third=0;for(int i:last)third+=i;
        if(done+third+2*(int(vars.size())-idx)<target)return false;
        if(idx==int(vars.size()))return true;
        auto [a,i]=vars[idx];
        for(int v=2;v>=0;v--){q[a][i]=v;if(dfs(idx+1,done+v)){q[a][i]=0;return true;}}
        q[a][i]=0;return false;
    };
    return dfs(0,0);
}
int main(){
    vector<Action> group=actions();
    vector<uint8_t> done(count_mask);
    array<vector<int>,13> by_size;
    for(int a=0;a<count_mask;++a)by_size[weight(a)].push_back(a);
    // t=b+r, the one-flat intersection rank never exceeds r+#positive first cells.
    // These universal 2-flat caps correspond to residual budget t-4.
    const array<int,29> cap={0,0,0,0,0,0,0,1,1,1,1,2,3,3,4,4,4,5,5,6,7,8,9,10,12,12,12,12,16};
    array<int,30> best;best.fill(36);
    long long triples=0;
    for(int A=0;A<count_mask;++A){
        if(done[A])continue;
        vector<int> stabilizer;
        for(size_t i=0;i<group.size();++i){
            int a=transform(A,group[i].left);done[a]=1;
            if(a==A)stabilizer.push_back((int)i);
        }
        vector<uint8_t> seenB(count_mask);
        vector<Counts> ax(count_mask);
        for(int C=0;C<count_mask;++C)ax[C]=marginal(A,C);
        for(int B=0;B<count_mask;++B){
            if(weight(B)<weight(A)||seenB[B])continue;
            for(int i:stabilizer)seenB[transform(B,group[i].right)]=1;
            Counts ab=ax[B];
            for(int nc=weight(B);nc<=12;++nc){
                int base=36-weight(A)-weight(B)-nc;
                if(base>=*max_element(best.begin()+11,best.end()))continue;
                for(int C:by_size[nc]){
                    ++triples;
                    int zero=0;
                    for(int i=0;i<12;++i)if(C>>i&1)zero+=ab[i];
                    // Ignore progressively easier thresholds where no improvement
                    // on current minimum is possible.
                    if(zero>cap[25])continue; // max t=25, t-4=21
                    Counts bc=marginal(B,C),ac=ax[C];
                    int nohitmax=0, occ[9]={}, nz[9]={};
                    for(int i=0;i<12;++i){
                        if(A>>i&1){nohitmax=max(nohitmax,(int)bc[i]);++nz[bc[i]];}else ++occ[bc[i]];
                        if(B>>i&1){nohitmax=max(nohitmax,(int)ac[i]);++nz[ac[i]];}else ++occ[ac[i]];
                        if(C>>i&1){nohitmax=max(nohitmax,(int)ab[i]);++nz[ab[i]];}else ++occ[ab[i]];
                    }
                    int labels=0;
                    for(int i=1;i<=8;++i)labels+=nz[i];
                    int outside_min=0;
                    if(zero){
                        int needed=4*zero;
                        outside_min=labels;
                        for(int f=8;f>=1&&needed>0;--f){
                            int extra=min(2*nz[f],(needed+f-1)/f);
                            outside_min+=extra;needed-=extra*f;
                        }
                        outside_min=max(outside_min,3*labels-2*zero);
                    }
                    for(int t=11;t<=29;++t){
                        if(zero && 4+outside_min>t)continue;
                        if(base>=best[t]||zero>cap[t-4]||(nohitmax&&7+4*nohitmax>t))continue;
                        int cost=base;
                        for(int k=1;k<=8;++k)if(occ[k]){
                            int extra=max(0,7+4*k-t-1);
                            if(extra>3){cost=100;break;}
                            cost+=extra*occ[k];
                        }
                        if(cost<best[t] && feasible(A,B,C,t-4))best[t]=cost;
                    }
                }
            }
        }
    }
    cout<<"{\"action_count\":"<<group.size()<<",\"visited_mask_triples\":"<<triples<<",\"lower_by_b_plus_r\":{";
    for(int t=11;t<=29;++t){ if(t>11)cout<<",";cout<<"\""<<t<<"\":"<<best[t]; }
    cout<<"}}\n";
}
