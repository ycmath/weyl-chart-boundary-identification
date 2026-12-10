// Exact <=73+8 criterion. Input whitespace-separated hex xy cells on stdin.
// Always valid as a test of (minimum hits >=3 and unsigned first signature injective).
#include <algorithm>
#include <array>
#include <bit>
#include <iomanip>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using A4=std::array<int,4>;
using A16=std::array<int,16>;
struct Split { A4 basis_points,section; A16 row,index; };

std::vector<Split> splits(){
    std::set<A4> dirs;
    for(int a=1;a<16;++a) for(int b=1;b<16;++b) if(b!=a){
        A4 p{0,a,b,a^b};std::sort(p.begin(),p.end());dirs.insert(p);
    }
    std::vector<Split> out;
    for(A4 p:dirs){
        Split s{};s.basis_points=p; s.row.fill(-1);
        int n=0;
        for(int x=0;x<16;++x)if(s.row[x]<0){
            s.section[n]=x;
            for(int k=0;k<4;++k){s.row[x^p[k]]=n;s.index[x^p[k]]=k;}
            ++n;
        }
        if((s.section[0]^s.section[1]^s.section[2]^s.section[3])!=0)
            throw std::logic_error("nonlinear section");
        out.push_back(s);
    }
    return out;
}

struct Choice { A4 sigma{-1,-1,-1,-1},t{-1,-1,-1,-1}; };
struct Outcome { std::string reason="pass";std::vector<A16> maps;long long classes=0; };

A16 materialize(const Choice& p,const Split& I,const Split& O,const A4& f){
    A16 g{};for(int x=0;x<16;++x){
        int i=I.row[x];g[x]=O.section[p.sigma[i]]^O.basis_points[p.t[i]^f[I.index[x]]];
    }
    return g;
}

using Blocks=std::array<std::array<A4,4>,4>;
bool duplicate(int k,const std::vector<int>& rows,const std::vector<int>& cols,const Blocks& hits,
               Choice& first,Choice& second){
    std::array<Choice,4> seen;int exists=0;
    std::vector<int> perm=cols;
    do {
        Choice c;
        for(int j=0;j<k;++j)c.sigma[rows[j]]=perm[j];
        const int i=rows[0],j=rows[1],h=k==3?rows[2]:0;
        for(int a=0;a<4;++a)if(!hits[i][perm[0]][a])
        for(int b=0;b<4;++b)if(!hits[j][perm[1]][b])
        for(int v=0;v<(k==3?4:1);++v)if(k!=3||!hits[h][perm[2]][v]){
            c.t[i]=a;c.t[j]=b;if(k==3)c.t[h]=v;
            const int w=a^b^v;
            if(exists>>w&1){
                first=seen[w];second=c;
                int next=w,used=0;
                for(int r:cols)used|=1<<r;
                for(int r=0;r<4;++r)if(c.sigma[r]<0){
                    int col=0;while(used>>col&1)++col;used|=1<<col;
                    first.sigma[r]=second.sigma[r]=col;
                    first.t[r]=second.t[r]=next;
                    next=0;
                }
                return true;
            }
            exists|=1<<w;seen[w]=c;
        }
    }while(std::next_permutation(perm.begin(),perm.end()));
    return false;
}

Outcome decide(const std::vector<std::pair<int,int>>& board){
    Outcome out;auto dirs=splits();
    std::array<std::vector<std::vector<int>>,4> side;
    for(int m=0;m<16;++m){int k=std::popcount((unsigned)m);if(k!=2&&k!=3)continue;
        std::vector<int> ids;for(int i=0;i<4;++i)if(m>>i&1)ids.push_back(i);
        side[k].push_back(ids);
    }
    for(int ix=0;ix<35;++ix)for(const auto& O:dirs){
        const auto& I=dirs[ix]; A4 f{0,1,2,3};
        do{
            ++out.classes;
            Blocks hits{};
            for(auto [x,y]:board)
                ++hits[I.row[x]][O.row[y]][f[I.index[x]]^O.index[y]];
            // A single input partition contains every map as output direction,
            // slope, quotient permutation and three independent labels vary.
            if(ix==0){
                A4 s{0,1,2,3};
                do{
                    for(int a=0;a<4;++a)for(int b=0;b<4;++b)for(int c=0;c<4;++c){
                        A4 t{a,b,c,a^b^c};int j=0;
                        for(int r=0;r<4;++r)j+=hits[r][s[r]][t[r]];
                        if(j<3){out.reason="under_three";out.maps={materialize({s,t},I,O,f)};return out;}
                    }
                }while(std::next_permutation(s.begin(),s.end()));
            }
            for(int k:{2,3})for(const auto& rows:side[k])for(const auto& cols:side[k]){
                Choice a,b;
                if(duplicate(k,rows,cols,hits,a,b)){
                    out.reason=k==2?"two_cosets":"three_cosets";
                    out.maps={materialize(a,I,O,f),materialize(b,I,O,f)};return out;
                }
            }
        }while(std::next_permutation(f.begin()+1,f.end()));
    }
    return out;
}

int main(){
    std::vector<std::pair<int,int>> cells;std::set<int> seen;
    for(std::string z;std::cin>>z;){
        std::size_t used=0;int a=std::stoi(z,&used,16);
        if(z.size()!=2||used!=2||a<0||!seen.insert(a).second)
            throw std::invalid_argument("expected unique two-digit hexadecimal cells");
        cells.emplace_back(a/16,a%16);
    }
    auto answer=decide(cells);
    std::cout<<"{\"rule\":\""<<answer.reason<<"\",\"classes\":"<<answer.classes<<",\"maps\":[";
    bool first=true;for(auto g:answer.maps){if(!first)std::cout<<",";first=false;std::cout<<"[";
        for(int x=0;x<16;++x){if(x)std::cout<<",";std::cout<<g[x];}std::cout<<"]";}
    std::cout<<"]}\n";
}
