// Exhaustive fixed-mask test for the unsigned affine graph on three bits.
// Rows store *unqueried* columns, hence w[mask] is the number of probes.
// See ../theory/UNSIGNED_FIRST.md for row normalization, group actions, the rank-one filter,
// the 28-point classification and labelled counts. Uses C++17.
#include <cstdio>
#include <vector>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
using namespace std;
int w[256],row[8],lim,eps,allowed[256][256],countN=0;
using U=unsigned long long;
vector<U> gs;
vector<array<int,256>> perms;
long long visited[9],cand=0,rea=0;
int wt(int x){return __builtin_popcount(x);}
bool plane(int a,int b,int c,int d){
 return allowed[a&b][c&d]&&allowed[a&c][b&d]&&allowed[a&d][b&c];
}
void test(){
 ++cand;U F=0;
 for(int j=0;j<8;j++)F|=(U)(255^row[j])<<(8*j);
 int minhit=99;for(U g:gs){int h=__builtin_popcountll(g&F);if(h<eps)return;minhit=min(minhit,h);}
 U key[4096]={};unsigned char used[4096]={};
 for(U g:gs){U t=F&g;U h=t^(t>>30);h*=0xbf58476d1ce4e5b9ULL;h^=h>>27;h*=0x94d049bb133111ebULL;h^=h>>31;int idx=h&4095;while(used[idx]&&key[idx]!=t)idx=(idx+1)&4095;if(used[idx])return;used[idx]=1;key[idx]=t;}
 if(lim==28){
  bool classified=false;
  for(int t=0;t<2;t++){
   int ids=0,count=0,sum=0;bool good=true;
   for(int k=0;k<8;k++){
    int hits=0;for(int j=0;j<8;j++)hits+=(F >> (t ? 8*j+k : 8*k+j))&1U;
    if(hits){good&=hits==7;count++;ids|=1<<k;sum^=k;}
   }
   classified|=good&&count==4&&sum!=0;
  }
  if(!classified){fprintf(stderr,"Unclassified 28-probe design!\n");exit(8);}
 }
 rea++;if(rea<=32)printf("feasible %llx hit %d\n",F,minhit);fflush(stdout);
}
void rec(int dep,int sum, vector<int> const &st){
 ++visited[dep];if(dep==8){if(sum==lim)test();return;}
 int lower=0;
 if(dep==1)lower=w[row[0]];
 if(dep==2)lower=w[row[1]];
 if(dep>=3)lower=w[row[2]];
 if(dep>=5)lower=w[row[4]];
 int maxw=lim-sum-(7-dep)*lower;
 bool seen[256]={};
 for(int a=0;a<256;a++){
  if(w[a]<lower||w[a]>maxw||sum+w[a]+(7-dep)*8<lim||seen[a])continue;
  if((dep==0||dep==1||dep==2||dep==4)&&(8-dep)*w[a]+sum>lim)continue;
  if(dep>=3){bool ok=true;for(int b=0;b<dep;b++)for(int c=b+1;c<dep;c++){int d=dep^b^c;if(d>c&&d<dep&&!plane(a,row[b],row[c],row[d])){ok=false;break;}}if(!ok)continue;}
  vector<int> st2;
  for(int k:st){seen[perms[k][a]]=true;if(perms[k][a]==a)st2.push_back(k);}
  row[dep]=a;rec(dep+1,sum+w[a],st2);
 }
}
int main(int argc,char**argv){
 lim=argc>1?atoi(argv[1]):27;eps=argc>2?atoi(argv[2]):lim-24;
 int matches[256][8]={};
 for(int a=0;a<256;a++){w[a]=8-wt(a);for(int v=1;v<8;v++)for(int u=0;u<8;u++)if(u<(u^v)&&((a>>u)&(a>>(u^v))&1)) matches[a][v]|=1<<u;}
 for(int a=0;a<256;a++)for(int b=0;b<256;b++){
  bool ok=true;for(int v=1;v<8;v++)if(matches[a][v]&&matches[b][v]&&wt(matches[a][v]|matches[b][v])>1){ok=false;break;}
  allowed[a][b]=ok;
 }
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)if(a!=b)for(int c=1;c<8;c++)if(c!=a&&c!=b&&c!=(a^b))for(int t=0;t<8;t++){
  array<int,256> p{};U g=0;for(int j=0;j<8;j++){p[1<<j]=1<<(t^((j&1)?a:0)^((j&2)?b:0)^((j&4)?c:0));g|=(U)p[1<<j]<<(8*j);}for(int m=1;m<256;m++)if(wt(m)>1)p[m]=p[m&-m]|p[m&(m-1)];perms.push_back(p);gs.push_back(g);
 }
 vector<int> gr;for(int i=0;i<(int)gs.size();i++)gr.push_back(i);rec(0,0,gr);
 printf("first=%d minhit=%d survivors=%lld feasible=%lld visits",lim,eps,cand,rea);for(auto x:visited)printf(" %lld",x);printf("\n");
}
