/* Enumerate first-batch masks on two 4-by-4 blocks. All arithmetic is integral.
   Compile: c++ -O3 -std=c++17 known_parity.cpp -o known_parity
   Run: ./known_parity -- solve budgets in increasing order. */
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint32_t;
int bits(U a){return __builtin_popcount(a);}
int first(U a){return __builtin_ctz(a);}
U bit(int i){return U(1)<<i;}
using Perm=std::array<int,4>;
struct Obs{U hits=0, joined=0; std::vector<U> remaining;};
std::vector<U> graphs;
std::vector<int> small[17], large[17];
U reindex(U m,const Perm& a,const Perm& b,bool tr){
    U ans=0;
    for(;m;m&=m-1){int i=first(m),x=a[i/4],y=b[i%4];ans|=bit(tr?4*y+x:4*x+y);}
    return ans;
}
void initialize(){
    Perm a{0,1,2,3};
    std::vector<Perm> perms;
    do{perms.push_back(a);}while(std::next_permutation(a.begin(),a.end()));
    bool seen_small[65536]{},seen_large[65536]{};
    for(U m=0;m<65536;++m){
        if(!seen_small[m]){
            small[bits(m)].push_back(m);
            for(const auto& r:perms)for(const auto& c:perms)for(bool tr:{false,true})
                seen_small[reindex(m,r,c,tr)]=true;
        }
        if(!seen_large[m]){
            large[bits(m)].push_back(m);
            for(int h=0;h<4;++h)for(int j=0;j<4;++j){
                Perm r{},c{};
                for(int i=0;i<4;++i){r[i]=i^h;c[i]=i^j;}
                seen_large[reindex(m,r,c,false)]=true;
            }
        }
    }
    for(const auto& lin:perms)if(lin[0]==0)
        for(int a=0;a<4;++a)for(int b=0;b<4;++b){
            U m=0;
            for(int x=0;x<4;++x)m|=bit(4*x+(lin[x]^a))|bit(16+4*x+(lin[x]^b));
            graphs.push_back(m);
        }
}
// Choose 'needed' unmeasured addresses, no two lying on the same surviving graph.
bool packing(U remaining,const std::array<U,32>& conflicts,int needed){
    if(needed<=0)return true;
    if(bits(remaining)<needed)return false;
    int point=-1,degree=-1;
    for(U s=remaining;s;s&=s-1){
        int i=first(s), d=bits(remaining&conflicts[i]);
        if(d>degree){degree=d;point=i;}
    }
    if(degree<=1)return true;
    return packing(remaining&~conflicts[point],conflicts,needed-1)||
           packing(remaining&~bit(point),conflicts,needed);
}
bool feasible(U f,int budget){
    int limit=budget-bits(f);
    std::array<Obs,96> groups; int count=0;
    for(U g:graphs){
        U h=g&f;
        if(7-bits(h)>limit)return false;
        int j=0;while(j<count&&groups[j].hits!=h)++j;
        if(j==count){groups[j].hits=h;++count;}
        groups[j].remaining.push_back(g&~f);
        groups[j].joined|=g&~f;
    }
    for(int j=0;j<count;++j){
        auto& grp=groups[j];
        int needed=bits(grp.joined)-limit;
        if(needed<=0)continue;
        if(needed>(int)grp.remaining.size())return false;
        std::array<U,32> conflicts{};
        for(U g:grp.remaining)for(U s=g;s;s&=s-1) conflicts[first(s)] |= g;
        if(!packing(grp.joined,conflicts,needed))return false;
    }
    return true;
}
int main(){
    initialize();
    for(int budget=16;budget<=25;++budget){
        long long tried=0;
        bool found=false;U witness=0;
        for(int size=0;size<=32&&!found;++size){
            if(size+7-size/4>budget)continue;
            for(int left=0;left<=size/2&&!found;++left){
                int right=size-left;if(right>16)continue;
                for(int a:small[left]){
                    for(int b:large[right]){
                        U m=U(a)|(U(b)<<16);++tried;
                        if(feasible(m,budget)){found=true;witness=m;break;}
                    }
                    if(found)break;
                }
            }
        }
        std::cout<<budget<<" "<<tried<<" "<<(found?1:0)<<" "<<witness<<std::endl;
        if(found)break;
    }
}
