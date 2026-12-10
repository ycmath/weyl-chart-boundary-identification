#include <cstdint>
#include <cstring>
#include <algorithm>
using namespace std;
extern "C" void occscore(const char*data,const int32_t*idx,int n,const int64_t*A,const int64_t*B,int th0,int64_t*out){
    int order[17][17];for(int a=0;a<17;a++){for(int c=0;c<17;c++)order[a][c]=c;sort(order[a],order[a]+17,[&](int x,int y){return B[17*a+x]<B[17*a+y];});}
    int64_t comb[17];char last[16]={};int ra[17]={},ca[17],ri[16],nr=0;
    auto one=[&](int a,int const*o){
       int left=a;int64_t val=0;
       for(int c=max(th0-a+1,1);c<17;c++){left-=o[c];val+=o[c]*B[17*a+c];}
       if(left<0)return int64_t(1LL<<48);
       for(int z=0;z<17 &&left;z++){
         int c=order[a][z];if(!c||a+c>th0)continue;
         int k=min(left,o[c]);val+=k*B[17*a+c];left-=k;
       }return left?int64_t(1LL<<48):val;};
    int64_t col[17];
    for(int j=0;j<n;j++){
      const char*r=data+34LL*idx[j],*c=r+17;
      if(memcmp(last,r,16)){memcpy(last,r,16);memset(ra,0,sizeof(ra));nr=0;for(int i=0;i<16;i++)ra[r[i]-97]++;
         for(int a=1;a<17;a++)if(ra[a])ri[nr++]=a;
         for(int b=0;b<17;b++){comb[b]=0;for(int a=0;a<17;a++)comb[b]+=ra[a]*A[a*17+b];col[b]=one(b,ra);}
      }
      memset(ca,0,sizeof(ca));for(int i=0;i<16;i++)ca[c[i]-97]++;
      int64_t s=0,s1=0,s2=0;
      for(int b=0;b<17;b++)if(ca[b]){s+=ca[b]*comb[b];s2+=ca[b]*col[b];}
      for(int z=0;z<nr;z++){int a=ri[z];s1+=ra[a]*one(a,ca);}
      out[j]=s+max(s1,s2);
    }
}
