#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using M=uint64_t; using Bits=array<M,5>;
int id[16][16],u0[120],u1[120],qs[16],deg[7],n,limit,blimit=11,piv;
Bits full,table[120][112];
array<unsigned char,14> cells[120][294];
unsigned long long lift_count=0,trips=0,fives=0,reps=0,calls=0;
bool chosen[112]{};
struct Trio { Bits a,b; };
int proj(int y,int v){ // delete pivot bit of v from a quotient representative.
 int i=__builtin_ctz(v);
 if((y>>i)&1)y^=v;
 return (y&((1<<i)-1))|((y>>(i+1))<<i);
}
void init(){
 vector<array<int,7>> maps;
 for(int a=0;a<8;++a)for(int b=0;b<8;++b)for(int c=0;c<8;++c){
  array<int,7> g;int seen=1;
  for(int x=1;x<8;++x){g[x-1]=((x&1)?a:0)^((x&2)?b:0)^((x&4)?c:0);seen|=1<<g[x-1];}
  if(__builtin_popcount(seen)==4)maps.push_back(g);
 }
 int cnt=0;
 for(int a=0;a<16;++a)for(int b=a+1;b<16;++b){
  int i=id[a][b]=id[b][a]=cnt++;u0[i]=a;u1[i]=b;
  for(int j=0;j<294;++j){
   int len=0;
   for(int p=0;p<112;++p)if(proj((p%16)^a,a^b)==maps[j][p/16]){
    table[i][p][j/64]|=1ull<<(j%64);cells[i][j][len++]=p;
   }
   if(len!=14)abort();
  }
 }
 for(int j=0;j<294;++j)full[j/64]|=1ull<<(j%64);
}
int first_miss(Bits const& b){for(int k=0;k<5;++k)if(M v=full[k]&~b[k])return 64*k+__builtin_ctzll(v);return -1;}
int miss_for_pair(int pair){
 Bits cover{};
 for(int i=0;i<n;++i)for(int k=0;k<5;++k)cover[k]|=table[pair][qs[i]][k];
 return first_miss(cover);
}
void add(int p){if(chosen[p]||n>=16)abort();chosen[p]=true;deg[p/16]++;qs[n++]=p;}
void pop(int p){if(!chosen[p]||qs[n-1]!=p)abort();chosen[p]=false;--deg[p/16];--n;}
void complete5(vector<int> const&p,int next,int a,int b){
 for(;next<(int)p.size();++next){
  int pair=p[next],m=miss_for_pair(pair);
  if(m<0)continue;
  if(n==limit)return;
  for(int e:cells[pair][m])if(!chosen[e]&&deg[e/16]<blimit){add(e);complete5(p,next,a,b);pop(e);}
  return;
 }
 fives++;
 if(fives==1){cerr<<"five local witness "<<limit<<" U=0,1,2,"<<a<<","<<b<<" cells:";for(int i=0;i<n;++i)cerr<<" "<<qs[i];cerr<<"\n";}
}
void extend3(Trio const& hits){
 calls++;
 int i02=id[0][2],i12=id[1][2],pair=i02,miss=first_miss(hits.a);
 if(miss<0){pair=i12;miss=first_miss(hits.b);}
 if(miss>=0){
  if(n==limit)return;
  for(int e:cells[pair][miss])if(!chosen[e]&&deg[e/16]<blimit){
   Trio t=hits;for(int k=0;k<5;++k){t.a[k]|=table[i02][e][k];t.b[k]|=table[i12][e][k];}
   add(e);extend3(t);pop(e);
  }
  return;
 }
 trips++;
 vector<int> ok;
 for(int a=3;a<16;++a)if(n<limit||(miss_for_pair(id[0][a])<0&&miss_for_pair(id[1][a])<0&&miss_for_pair(id[2][a])<0))ok.push_back(a);
 for(int a:ok)for(int b:ok)if(a<b){vector<int> targets={id[0][a],id[1][a],id[2][a],id[0][b],id[1][b],id[2][b],id[a][b]};complete5(targets,0,a,b);}
}
void lift(vector<int> const& pat,int index,Trio const& hits){
 if(index==(int)pat.size()){lift_count++;extend3(hits);return;}
 int i02=id[0][2],i12=id[1][2];
 for(int p:{2*pat[index],2*pat[index]+1}){
  if(deg[p/16]>=blimit)continue;
  Trio t=hits;for(int k=0;k<5;++k){t.a[k]|=table[i02][p][k];t.b[k]|=table[i12][p][k];}
  add(p);lift(pat,index+1,t);pop(p);
 }
}
int main(int argc,char**argv){
 if(argc<3)return 2;limit=atoi(argv[1]);if(limit>15)return 2;blimit=argc>3?atoi(argv[3]):11;init();
 ifstream f(argv[2]);if(!f)return 3;
 M m;int orb;
 while(f>>m>>orb){
  vector<int> pat;for(int j=0;j<56;++j)if(m>>j&1)pat.push_back(j);
  lift(pat,0,Trio{});reps++;
 }
 cout<<"{\"reps\":"<<reps<<",\"lifts\":"<<lift_count<<",\"calls\":"<<calls<<",\"triple_paths\":"<<trips<<",\"five_paths\":"<<fives<<"}\n";
}
