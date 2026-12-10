// Whole-board upper bound on the sum of the 32 squared degrees.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
using namespace std;
using Degrees=array<int,16>;
int p,cap,ptop,max_score;
Degrees r{};
int prefix_four(){return r[0]+r[1]+r[2]+r[3];}
void visit(int i,int remaining,int limit,int squares,int active){
    if(i==16){
        if(remaining||active<6||prefix_four()>ptop)return;
        // Transpose the board to make the largest row at least the largest column.
        int C=min(r[0],cap-r[0]),previous=0,other=0;
        if(C<1)return;
        for(int k=1;k<=16;k++){
            int edge_bound=0;
            for(int d:r)edge_bound+=min(d,k);
            int prefix=min(k*C,edge_bound);
            int part=prefix-previous;
            other+=part*part;previous=prefix;
        }
        if(previous==p)max_score=max(max_score,squares+other);
        return;
    }
    for(int value=min(limit,remaining);value>=0&&value*(16-i)>=remaining;--value){
        r[i]=value;
        visit(i+1,remaining-value,value,squares+value*value,active+int(value>0));
    }
}
int main(int argc,char**argv){
    if(argc!=5)return 1;
    p=atoi(argv[1]);int b=atoi(argv[2]);cap=max(atoi(argv[3]),atoi(argv[4]));
    int block_min=max(0,8-b/4),outside=2*block_min;
    while(outside<16 && 16*outside>outside*outside+15*(outside-2*block_min)*(outside-2*block_min))++outside;
    ptop=p-outside;
    visit(0,p,16,0,0);
    cout<<max_score<<"\n";
}
