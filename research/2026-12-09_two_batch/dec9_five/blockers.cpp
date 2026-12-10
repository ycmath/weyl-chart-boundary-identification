#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using M=uint64_t;
using B=array<M,5>;
int wt(M m){return __builtin_popcountll(m);}
int lo(M m){return __builtin_ctzll(m);}
vector<array<int,7>> graph;
B cover[56]{};
unsigned long long nodes=0,solutions=0;
int limit;
bool any(B b){for(M m:b)if(m)return true;return false;}
void visit(B miss,M chosen,M free,int depth){
 ++nodes;
 if(!any(miss)){
  B seen{},dup{};
  for(M a=chosen;a;a&=a-1){int i=lo(a);for(int k=0;k<5;++k){dup[k]|=seen[k]&cover[i][k];seen[k]|=cover[i][k];}}
  for(M a=chosen;a;a&=a-1){int i=lo(a);bool exclusive=false;for(int k=0;k<5;++k)exclusive|=bool(cover[i][k]&~dup[k]);if(!exclusive)return;}
  cout<<chosen<<"\n";solutions++;return;
 }
 if(depth==limit)return;
 int remain=0,slots=limit-depth,counts[56]{},hist[43]{};
 for(M m:miss)remain+=wt(m);
 for(M a=free;a;a&=a-1){int i=lo(a);for(int k=0;k<5;++k)counts[i]+=wt(cover[i][k]&miss[k]);++hist[counts[i]];}
 int cap=0;
 for(int i=42;i&&slots;--i){int n=min(hist[i],slots);cap+=i*n;slots-=n;}
 if(cap<remain)return;
 int best=8,bscore=1000,ids[7]{};
 for(int k=0;k<5;++k)for(M u=miss[k];u;u&=u-1){
  int row=64*k+lo(u),score=0,n=0,t[7];
  for(int i:graph[row])if(free>>i&1){t[n++]=i;score+=counts[i];}
  if(!n)return;
  if(n<best || (n==best && score<bscore)){copy(t,t+n,ids);bscore=score;best=n;}
 }
 stable_sort(ids,ids+best,[&](int a,int b){return counts[a]>counts[b];});
 for(int n=0;n<best;++n){int i=ids[n];B next;for(int k=0;k<5;++k)next[k]=miss[k]&~cover[i][k];M m=M(1)<<i;free^=m;visit(next,chosen|m,free,depth+1);}
}
int main(int argc,char**argv){
 limit=argc>1?atoi(argv[1]):14;
 for(int a=0;a<8;++a)for(int b=0;b<8;++b)for(int c=0;c<8;++c){
  unsigned seen=1;array<int,7> g;
  for(int x=1;x<8;++x){int y=((x&1)?a:0)^((x&2)?b:0)^((x&4)?c:0);g[x-1]=8*(x-1)+y;seen|=1<<y;}
  if(wt(seen)!=4)continue;
  int idx=graph.size();graph.push_back(g);for(int v:g)cover[v][idx/64]|=M(1)<<(idx%64);
 }
 B missing{};for(int i=0;i<(int)graph.size();++i)missing[i/64]|=M(1)<<(i%64);
 visit(missing,0,(M(1)<<56)-1,0);
 cerr<<"{\"nodes\":"<<nodes<<",\"minimal\":"<<solutions<<"}\n";
}
