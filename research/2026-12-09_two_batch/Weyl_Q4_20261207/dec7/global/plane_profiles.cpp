#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
using P=array<int,3>;
int weight(P a){return a[0]+2*a[1]+3*a[2];}
int row_bound(P a,P b,P c){
    int answer=0;
    for(int w=1;w<=3;++w){
        if(!a[w-1]) continue;
        P remain=c;int n=0;
        for(int v=1;v<=3;++v){
            int needed=b[v-1];
            for(int t=max(1,7-v-w);t<=3 && needed;++t){
                int z=min(remain[t-1],needed);
                n+=z;
                remain[t-1]-=z;
                needed-=z;
            }
        }
        answer+=a[w-1]*n;
    }
    return answer;
}
int main(){
    vector<P> ps;
    for(int a=0;a<=12;++a)for(int b=0;b+a<=12;++b)for(int c=0;a+b+c<=12;++c)if(a+b+c)ps.push_back({a,b,c});
    sort(ps.begin(),ps.end(),[](P a,P b){return weight(a)<weight(b);});
    array<int,28> best{};
    for(int a=0;a<(int)ps.size();++a)
    for(int b=a;b<(int)ps.size();++b)
    for(int c=b;c<(int)ps.size();++c){
       int cost=weight(ps[a])+weight(ps[b])+weight(ps[c]);if(cost>27)break;
       best[cost]=max(best[cost],min({row_bound(ps[a],ps[b],ps[c]),row_bound(ps[b],ps[c],ps[a]),row_bound(ps[c],ps[a],ps[b])}));
    }
    for(int i=0;i<28;++i){if(i)best[i]=max(best[i],best[i-1]);cout<<i<<" "<<best[i]<<endl;}
}
