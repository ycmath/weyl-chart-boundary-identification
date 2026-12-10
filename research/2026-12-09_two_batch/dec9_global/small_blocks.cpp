// Exhaust all 8-by-8 blocks with 9 or 10 cells and no line of length 7.
// The input and output groups both preserve affine slopes. The output lists
// representative witnesses, not isomorphism classes (some stabilizers remain).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Perm = std::array<int,8>;
using Board = std::array<int,8>;
using Cover = std::array<std::uint8_t,168>;
constexpr int max_degree=6;
int pop(int x){return std::popcount(static_cast<unsigned>(x));}

struct Search {
    int n;
    std::vector<Perm> affine,linear;
    std::array<std::vector<int>,9> subsets;
    int action[1344][256]{}, shifted[168][8][256]{};
    std::set<Board> profiles;
    Board order{};
    std::vector<Board> witnesses;

    explicit Search(int size):n(size) {
        for(int a=1;a<8;++a) for(int b=1;b<8;++b) if(a!=b)
        for(int c=1;c<8;++c) if(c!=a && c!=b && c!=(a^b)){
            Perm p{};
            for(int x=0;x<8;++x)p[x]=((x&1)?a:0)^((x&2)?b:0)^((x&4)?c:0);
            linear.push_back(p);
            for(int z=0;z<8;++z){
                Perm t=p;
                for(int& y:t)y^=z;
                affine.push_back(t);
            }
        }
        if(linear.size()!=168 || affine.size()!=1344)throw std::logic_error("groups");
        for(int m=0;m<256;++m){
            subsets[pop(m)].push_back(m);
            for(int y=0;y<8;++y) if(m>>y&1){
                for(int i=0;i<1344;++i)action[i][m]|=1<<affine[i][y];
                for(int i=0;i<168;++i)for(int x=0;x<8;++x)
                    shifted[i][x][m]|=1<<(linear[i][x]^y);
            }
        }
    }

    void row_profiles(Board& row,int i,int left){
        if(i==8){
            if(left!=0)return;
            Board best=row;
            for(const auto& g:affine){
                Board q{};
                for(int x=0;x<8;++x)q[g[x]]=row[x];
                best=std::max(best,q);
            }
            profiles.insert(best);
            return;
        }
        for(int k=0;k<=std::min(max_degree,left);++k){
            row[i]=k;
            row_profiles(row,i+1,left-k);
        }
    }

    void visit(const Board& sizes,int level,int used,const std::vector<int>& stabilizer,
               const Cover& covered,Board board,Board degrees){
        if(used==n){
            witnesses.push_back(board);
            return;
        }
        const int x=order[level],k=sizes[x],threshold=7-(n-used-k);
        for(int mask:subsets[k]){
            bool valid=true;
            for(int y=0;y<8;++y)if((mask>>y&1) && degrees[y]==max_degree)valid=false;
            if(!valid)continue;
            std::vector<int> next_group;
            for(int g:stabilizer){
                int image=action[g][mask];
                if(image<mask){valid=false;break;}
                if(image==mask)next_group.push_back(g);
            }
            if(!valid)continue;
            Cover next{};
            for(int i=0;i<168;++i){
                int hit=covered[i]|shifted[i][x][mask];
                if(pop(hit)<threshold){valid=false;break;}
                next[i]=static_cast<std::uint8_t>(hit);
            }
            if(!valid)continue;
            Board next_degrees=degrees;
            for(int y=0;y<8;++y)next_degrees[y]+=(mask>>y)&1;
            board[x]=mask;
            visit(sizes,level+1,used+k,next_group,next,board,next_degrees);
        }
    }

    void run(){
        Board empty{}; Cover cover{};
        row_profiles(empty,0,n);
        empty.fill(0);
        std::vector<int> group(1344);std::iota(group.begin(),group.end(),0);
        for(const auto& sizes:profiles){
            std::iota(order.begin(),order.end(),0);
            std::stable_sort(order.begin(),order.end(),[&](int i,int j){return sizes[i]>sizes[j];});
            visit(sizes,0,0,group,cover,empty,empty);
        }
    }
};

int main(){
    std::cout<<"[";
    for(int n:{7,8,9,10}){
        if(n!=7)std::cout<<",";
        static Search* search;
        search=new Search(n);search->run();
        std::cout<<"{\"size\":"<<n<<",\"row_profiles\":"<<search->profiles.size()
                 <<",\"witnesses\":[";
        bool first=true;
        for(const Board& b:search->witnesses){
            if(!first)std::cout<<",";
            first=false;std::cout<<"[";
            for(int x=0;x<8;++x){if(x)std::cout<<",";std::cout<<b[x];}
            std::cout<<"]";
        }
        std::cout<<"]}";
        delete search;
    }
    std::cout<<"]\n";
}
