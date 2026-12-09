// Deterministic witness-directed local search. All negative decisions below
// are rigorous for the particular board, with no hypothesis on its first size.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Board=array<uint16_t,16>;
using Map=array<uint8_t,16>;
using Key=pair<uint64_t,uint16_t>;
struct Hash {
    size_t operator()(Key k) const {
        uint64_t z=k.first^(0x9e3779b97f4a7c15ULL*(1+k.second));
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        return (z^(z>>27))*0x94d049bb133111ebULL;
    }
};
array<int,65536> qr;
const int F[]={0,1,2,4,8};
vector<Map> group;
mt19937 rng(12072026);
int weight(uint16_t a){return popcount(a);}
int size(const Board& f){int p=0; for(auto row:f)p+=weight(row);return p;}
void generate() {
    array<int,16> eval{};
    for(int x=0;x<16;x++){
        int bit=5;eval[x]=1+2*x;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,bit++)
            if((x>>i&1)&&(x>>j&1))eval[x]|=1<<bit;
    }
    for(int s=0;s<65536;s++){
        int piv[11]={};
        for(int x=0;x<16;x++)if(s>>x&1){
            int v=eval[x];for(int i=10;i>=0;i--)if(v>>i&1){
                if(piv[i])v^=piv[i];else {piv[i]=v;++qr[s];break;}
            }
        }
    }
    for(int a=1;a<16;a++)for(int b=1;b<16;b++)for(int c=1;c<16;c++)
    for(int d=1;d<16;d++){
        int columns[]={a,b,c,d},s=0;Map g{};g[0]=0;
        for(int x=1;x<16;x++)g[x]=g[x&(x-1)]^columns[countr_zero((unsigned)x)];
        for(auto y:g)s|=1<<y;
        if(s!=65535)continue;
        for(int t=0;t<16;t++){Map h=g;for(auto& y:h)y^=t;group.push_back(h);}
    }
    if(group.size()!=322560)throw logic_error("AGL size");
    shuffle(group.begin(),group.end(),rng);
}
struct Failure{
    vector<int> graphs;
    int lower=0, min_rank=0;
    int observed=0;
    vector<int> priority;
};
Key signature(const Board& f,const Map& g){
    Key k={};for(int x=0;x<16;x++)if(f[x]>>g[x]&1){
        k.first|=uint64_t(g[x])<<(4*x);k.second|=1<<x;
    }
    return k;
}
uint16_t agreement(const Map& g,const Map& h){
    uint16_t s=0;for(int x=0;x<16;x++)if(g[x]==h[x])s|=1<<x;return s;
}
int incidence(const vector<int>& v,int hits) {
    array<int,256> freqs{};
    for(int i:v)for(int x=0;x<16;x++)if(!(hits>>x&1))++freqs[16*x+group[i][x]];
    sort(freqs.begin(),freqs.end(),greater<int>());
    int need=(11-qr[hits])*(int)v.size(),used=0;
    while(need>0&&used<256)need-=freqs[used++];
    return used;
}
Failure scan(const Board& f,int budget,int start=0){
    unordered_map<Key,vector<int>,Hash> buckets;
    for(int n=0;n<(int)group.size();n++){
        int i=(n+start)%group.size();
        auto k=signature(f,group[i]);auto& v=buckets[k];
        for(int j:v){
            int common=agreement(group[i],group[j]);
            int lower=22-qr[common]-qr[k.second];
            if(lower>budget)return {{i,j},lower,qr[k.second],n+1,{}};
        }
        v.push_back(i);
        if(v.size()==1 && 11-qr[k.second]>budget)
            return {v,11-qr[k.second],qr[k.second],n+1,{}};
        if(v.size()>2){
            int lower=incidence(v,k.second);
            if(lower>budget)return {v,lower,qr[k.second],n+1,{}};
        }
    }
    return {{},0,0,(int)group.size(),{}};
}
// A witness can cease to invalidate a board only if one of the observed
// common signs changes or some graph gains a new differing hit. For moves,
// favor cells that distinguish the largest number of previously equal pairs.
vector<pair<int,int>> newcells(const Board& f,const Failure& cert){
    vector<pair<int,int>> scores;int t=cert.graphs.size();
    for(int x=0;x<16;x++){
        int counts[16]={};for(int i:cert.graphs)counts[group[i][x]]++;
        for(int y=0;y<16;y++)if(counts[y]&&!(f[x]>>y&1))
            scores.push_back({counts[y]*(t-counts[y]),16*x+y});
    }
    return scores;
}
Board initial(int p,int kind){
    Board f{};
    if(kind==0 || kind==1){
        for(int x:F)f[x]=(kind==0?65532:65528);
    } else if(kind==2){
        for(int x:F)f[x]=65520;  // plane of four omissions
    } else if(kind==3){
        for(int x:{0,1,2,4,8,15})f[x]=0xfff0; // six-point affine circuit
    } else if(kind==4){
        for(int x:F)f[x]=0xffe8; // four independent omissions
    } else if(kind==5){
        for(int x=0;x<16;x++)for(int y=0;y<16;y++)
            if((x<3||y<3)&&rng()%2) f[x]|=1<<y;
    } else if(kind==6){
        for(int x=0;x<16;x++)for(int y=0;y<16;y++)
            if(((x^y)&3)==(((x>>2)*(x>>2))&3))f[x]|=1<<y;
    }
    while(size(f)>p){int c=rng()%256;if(f[c/16]>>(c%16)&1)f[c/16]^=1<<(c%16);}
    while(size(f)<p){int c=rng()%256;if(!(f[c/16]>>(c%16)&1))f[c/16]|=1<<(c%16);}
    return f;
}

int main(int argc,char** argv){
    int steps=argc>1?stoi(argv[1]):50;
    generate();
    ofstream witnesses;
    if(argc>2) {
        witnesses.open(argv[2]);
        if(!witnesses) throw runtime_error("witness output");
    }
    int count=0; map<int,int> bysize;map<size_t,int> bygroup;
    set<Board> seen; int max_tested=0; Board hardest{}; int hardest_p=0;
    vector<Board> unresolved;
    for(int p=56;p<=74;p++)for(int k=0;k<8;k++){
        Board f=initial(p,k);
        for(int s=0;s<steps;s++){
            if(!seen.insert(f).second){f=initial(p,k);continue;}
            auto result=scan(f,81-p, ((p*341+k)*469+s*43)%group.size());
            ++count;++bysize[p];++bygroup[result.graphs.size()];
            if(result.observed>max_tested){
                max_tested=result.observed;hardest=f;hardest_p=p;
            }
            if(witnesses.is_open()){
                witnesses<<result.lower;
                for(unsigned row:f)witnesses<<' '<<row;
                for(int i:result.graphs){
                    witnesses<<' ';
                    for(auto y:group[i])witnesses<<"0123456789abcdef"[y];
                }
                witnesses<<'\n';
            }
            if(result.graphs.empty()){unresolved.push_back(f);f=initial(p,k);continue;}
            auto cells=newcells(f,result);shuffle(cells.begin(),cells.end(),rng);
            stable_sort(cells.begin(),cells.end(),[](auto a,auto b){return a.first>b.first;});
            int added=cells.at(rng()%min<size_t>(5,cells.size())).second;
            int removed;
            do{removed=rng()%256;}while(!(f[removed/16]>>(removed%16)&1));
            f[added/16]|=1<<(added%16); f[removed/16]^=1<<(removed%16);
        }
    }
    cout<<"{\"seed\":12072026,\"steps\":"<<steps<<",\"unique_boards\":"<<count
       <<",\"unresolved\":"<<unresolved.size()<<",\"by_first_size\":{";
    int c=0;for(auto [n,v]:bysize){if(c++)cout<<',';cout<<'\"'<<n<<"\":"<<v;}
    cout<<"},\"by_witness_maps\":{";c=0;for(auto [n,v]:bygroup){if(c++)cout<<',';cout<<'\"'<<n<<"\":"<<v;}
    cout<<"},\"max_scanned_supports\":"<<max_tested<<",\"hardest_first\":"<<hardest_p
        <<",\"hardest_row_masks\":[";for(int x=0;x<16;x++){if(x)cout<<',';cout<<hardest[x];}
    cout<<"],\"unresolved_row_masks\":[";c=0;for(auto f:unresolved){if(c++)cout<<','; cout<<'[';for(int x=0;x<16;x++){if(x)cout<<',';cout<<f[x];}cout<<']';}
    cout<<"]}\n";
}
