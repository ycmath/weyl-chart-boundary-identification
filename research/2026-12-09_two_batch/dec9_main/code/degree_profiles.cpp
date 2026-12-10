#include <array>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <cstdlib>
using namespace std;
using A=array<int,16>;
int main(int argc,char**argv){
 int p=atoi(argv[1]),theta=atoi(argv[2]),no=atoi(argv[3]),top=atoi(argv[4]),mins=atoi(argv[5]),nonzero=atoi(argv[6]);
 A r{},c{};long long n=0,k=0;int best=0;ostream *out=nullptr;ofstream ff;if(argc>7){ff.open(argv[7]);out=&ff;}
 auto Rrec=[&](auto&&self,int i,int rem,int up,int sr,int count,int pref)->void{
 if(i<16){for(int v=min(up,rem);v>=0&&v*(16-i)>=rem;--v){int w=pref+(i<5?v:0);if(w>top)continue;r[i]=v;self(self,i+1,rem-v,v,sr+v*v,count+(v>0),w);}return;}
 if(rem||count<nonzero)return;
 int R=r[0],C=min(R,theta-R);if(C*16<p)return;
 A bound{};int prev=0,sc=0;for(int t=1;t<=16;t++){int s=0;for(int v:r)s+=min(t,v);int f=min(t*C,s);bound[t-1]=f;sc+=(f-prev)*(f-prev);prev=f;}best=max(best,sr+sc);
 if(sr+sc<mins)return;
 auto crec=[&](auto&&visit,int j,int m,int upc,int ss,int nc)->void{
 if(j<16){int cap=min(upc,m);if(!cap&&m)return;
 int maximum=cap?(m/cap)*cap*cap+(m%cap)*(m%cap):0;if(ss+maximum+sr<mins)return;
 for(int v=cap;v>=0&&v*(16-j)>=m;--v){if(p-m+v>bound[j]||(j==4&&p-m+v>top))continue;c[j]=v;visit(visit,j+1,m-v,v,ss+v*v,nc+(v>0));}return;}
 if(m||nc<nonzero||ss+sr<mins||(r[0]==c[0]&&r<c))return;
 for(int a:r)if(count_if(c.begin(),c.end(),[&](int b){return a+b>no;})>a)return;
 for(int b:c)if(count_if(r.begin(),r.end(),[&](int a){return a+b>no;})>b)return;
 n++;if(out){for(int a:r)*out<<char('a'+a);*out<<" ";for(int b:c)*out<<char('a'+b);*out<<"\n";}
 };
 crec(crec,0,p,C,0,0);k++;};
 Rrec(Rrec,0,p,16,0,0,0);cout<<p<<" "<<theta<<" "<<no<<" "<<top<<" "<<mins<<" "<<nonzero<<" max "<<best<<" r "<<k<<" pairs "<<n<<endl;
}
