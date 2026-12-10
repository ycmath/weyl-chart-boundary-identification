#include <array>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <string>
using namespace std;
using A=array<int,16>;
int main(int argc,char**argv){
 int p=atoi(argv[1]),th0=atoi(argv[2]),L[3]={atoi(argv[3]),atoi(argv[4]),atoi(argv[5])},lh=atoi(argv[6]);
 int tbound[65];for(int h=0;h<65;h++){int need=5;for(int m=0;m<16;m++){
  int one=__builtin_popcount((unsigned)m&9),two=__builtin_popcount((unsigned)m&6),e=one+two;
  if(h<=p+e-max(L[one],L[two]))need=min(need,e);}
  tbound[h]=need;
 }
 auto valid=[&](A r,A c){
   if(r[0]+r[1]+r[2]+r[3]>p-lh||2*(p-r[0]-r[1]-r[2])<3*lh||4*(p-r[0]-r[1])<7*lh)return false;
   int nonz=count_if(c.begin(),c.end(),[](int k){return k>0;});
   for(int i=0;i<16;i++){if(i>0&&r[i]==r[i-1])continue;
    for(int j=i+1;j<16;j++){if(j>i+1&&r[j]==r[j-1])continue;
      int a=r[i],b=r[j],s=a+b;
      if(tbound[s+c[0]+c[1]]>=5)return false; if(s+c[0]+c[1]<=p-*max_element(L,L+3))continue;
      // For column k allocate two possible cells; mandatory minimum from thresholds
      // and maximum on a pair. Check local feasibility to a fixed opposite column.
      int min1=0,min2=0,minboth=0,up1=0,up2=0,upboth=0;
      for(int k=0;k<16;k++){
        int possible=0;
        for(int z=0;z<4;z++){
         if((!(z&1)&&a+c[k]>th0)||(!(z&2)&&b+c[k]>th0)||__builtin_popcount((unsigned)z)>c[k])continue;
         int min1off=0,min2off=0,minoff=0;bool ok=true;
         for(int l=0;l<16;l++)if(l!=k){
          int allowed=0;
          for(int w=0;w<4;w++){
           int u=bool(z&1)+bool(w&2),v=bool(z&2)+bool(w&1);
           if((!(w&1)&&a+c[l]>th0)||(!(w&2)&&b+c[l]>th0)||__builtin_popcount((unsigned)w)>c[l])continue;
           if(s+c[k]+c[l]<=p+u+v-max(L[u],L[v]))allowed|=1<<w;
          }
          if(!allowed){ok=false;break;}
          min1off+=!(allowed&5);min2off+=!(allowed&3);minoff+=(allowed&1)?0:((allowed&6)?1:2);
         }
         if(ok&&min1off+bool(z&1)<=a&&min2off+bool(z&2)<=b&&minoff+__builtin_popcount((unsigned)z)<=s)possible|=1<<z;
        }
        if(!possible)return false;
        min1+=!(possible&5);min2+=!(possible&3);minboth+=(possible&1)?0:((possible&6)?1:2);
        up1+=bool(possible&10);up2+=bool(possible&12);upboth+=(possible&8)?2:((possible&6)?1:0);
      }
      if(min1>a||min2>b||minboth>s||up1<a||up2<b||upboth<s)return false;
      if(j>0&&r[j]==0)break;
    }
   }return true;
 };
 string row,col;long long all=0,n=0;while(cin>>row>>col){++all;A a,b;for(int i=0;i<16;i++){a[i]=row[i]-'a';b[i]=col[i]-'a';}
 if(valid(a,b)&&valid(b,a)){n++;cout<<row<<" "<<col<<"\n";}}
 cerr<<p<<" "<<all<<" "<<n<<endl;
}
