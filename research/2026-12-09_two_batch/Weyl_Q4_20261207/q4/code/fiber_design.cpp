// Exact finite geometry. No signed charts need to be stored.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using Map = array<int, 16>;
using Board = array<int, 16>; // bit y at input x
const array<int, 5> frame = {0, 1, 2, 4, 8};

struct Basis {
    array<int, 11> pivots{};
    bool insert(int vector) {
        for (int i=10; i>=0; --i) if ((vector >> i) & 1) {
            if (pivots[i]) vector ^= pivots[i];
            else {pivots[i]=vector; return true;}
        }
        return false;
    }
};
int feature(int x) {
    int value=1 | (x<<1), next=5;
    for(int i=0;i<4;++i) for(int j=i+1;j<4;++j,++next)
        if ((x & (1<<i)) && (x & (1<<j))) value |= 1<<next;
    return value;
}
vector<Map> affine_maps() {
    vector<Map> answer;
    for(int a=1;a<16;++a) for(int b=1;b<16;++b)
    for(int c=1;c<16;++c) for(int d=1;d<16;++d) {
        Basis linear;
        if(!(linear.insert(a)&&linear.insert(b)&&linear.insert(c)&&linear.insert(d))) continue;
        array<int,4> cols={a,b,c,d};
        for(int offset=0;offset<16;++offset) {
            Map g; g[0]=offset;
            for(int x=1;x<16;++x) g[x]=g[x&(x-1)]^cols[__builtin_ctz(x)];
            answer.push_back(g);
        }
    }
    if(answer.size()!=322560) throw logic_error("group order");
    return answer;
}
struct Greedy {
    int cost=0, inputs=0;
};
Greedy information_set(const array<int,16>& weights) {
    array<int,16> indexes{};
    for(int x=0;x<16;++x) indexes[x]=x;
    stable_sort(indexes.begin(),indexes.end(),[&](int x,int z){return weights[x]<weights[z];});
    Greedy answer; Basis basis;
    for(auto x:indexes) if(basis.insert(feature(x))) {
        answer.cost+=weights[x]; answer.inputs|=(1<<x);
    }
    if(__builtin_popcount((unsigned)answer.inputs)!=11) throw logic_error("basis");
    return answer;
}
struct Result {
    int upper=0, lower=0, fibers=0, max_fiber=0, balanced=0;
    map<int,int> maps_by_upper;
};
Result assess(const Board& board,const vector<Map>& maps) {
    // Fixed support hits are common to the entire fiber and are available for free.
    vector<pair<array<unsigned char,16>,int>> signatures;
    for(int i=0;i<(int)maps.size();++i) {
        array<unsigned char,16> key{};
        for(int x=0;x<16;++x) if(board[x]&(1<<maps[i][x])) key[x]=maps[i][x]+1;
        signatures.emplace_back(key,i);
    }
    sort(signatures.begin(),signatures.end());
    Result out;
    for(size_t start=0;start<signatures.size();) {
        size_t end=start+1;
        while(end<signatures.size() && signatures[end].first==signatures[start].first) ++end;
        int size=end-start;
        ++out.fibers; out.max_fiber=max(out.max_fiber,size);
        array<int,16> lower{}, upper{}, outputs{};
        bool uniform=true;
        for(int x=0;x<16;++x) {
            if(signatures[start].first[x]) continue;
            array<int,16> freq{};
            for(size_t i=start;i<end;++i) ++freq[maps[signatures[i].second][x]];
            for(int y=0;y<16;++y) if(freq[y]) outputs[x]|=1<<y;
            upper[x]=__builtin_popcount((unsigned)outputs[x]);
            int peak=*max_element(freq.begin(),freq.end());
            lower[x]=size/peak; // floor is safe; exact whenever the coordinate is balanced
            if(upper[x]*peak!=size) uniform=false;
        }
        Greedy policy=information_set(upper);
        int lb=information_set(lower).cost;
        out.balanced+=uniform;
        if(uniform && policy.cost!=lb) throw logic_error("balanced mismatch");
        for(size_t i=start;i<end;++i) {
            const auto& g=maps[signatures[i].second];
            Basis b; int rank=0;
            for(int x=0;x<16;++x) {
                bool read=(board[x] & (1<<g[x])) ||
                          ((policy.inputs & (1<<x)) && (outputs[x] & (1<<g[x])));
                if(read) rank+=b.insert(feature(x));
            }
            if(rank!=11) throw logic_error("phase rank");
        }
        out.lower=max(out.lower,lb); out.upper=max(out.upper,policy.cost);
        out.maps_by_upper[policy.cost]+=size;
        start=end;
    }
    return out;
}
int main() {
    const auto maps=affine_maps();
    cout<<"[\n"; bool first=true;
    // Four omitted labels can be either an affine plane or an affine basis of a 3-flat.
    for(int holes: {0,1,3,7,15,23}) {
        Board board{}; for(int x:frame) board[x]=65535 ^ holes;
        if(!first) cout<<",\n";
        first=false;
        auto r=assess(board,maps);
        int p=5*(16-__builtin_popcount((unsigned)holes));
        cout<<"{\"common_hole_mask\":"<<holes<<",\"first\":"<<p
            <<",\"maps\":"<<maps.size()<<",\"fibers\":"<<r.fibers
            <<",\"balanced_fibers\":"<<r.balanced<<",\"max_fiber\":"<<r.max_fiber
            <<",\"second_lower\":"<<r.lower<<",\"second_upper\":"<<r.upper
            <<",\"total_lower\":"<<p+r.lower<<",\"total_upper\":"<<p+r.upper
            <<",\"maps_by_second_upper\":{";
        bool sep=false;for(auto [k,n]:r.maps_by_upper) {
            if(sep) cout<<",";
            sep=true;
            cout<<"\""<<k<<"\":"<<n;
        }
        cout<<"}}";
    }
    cout<<"\n]\n";
}
