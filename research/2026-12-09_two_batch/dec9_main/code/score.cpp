#include <cstdint>
#include <cstring>
// Profile records consist of two sorted 16-byte degree sequences and two separators.
extern "C" void score(const char *data, const int32_t *index, int n,
                      const int64_t *matrix, int64_t *result){
    int64_t row_cost[17]={}; char previous[16]={};
    for(int j=0;j<n;++j){
        const char *r=data+34LL*index[j], *c=r+17;
        if(memcmp(r,previous,16)!=0){
            memcpy(previous,r,16);
            for(int k=0;k<=16;k++){
                int64_t s=0;for(int i=0;i<16;i++)s+=matrix[(r[i]-'a')*17+k];
                row_cost[k]=s;
            }
        }
        int64_t s=0;for(int i=0;i<16;i++)s+=row_cost[c[i]-'a'];result[j]=s;
    }
}
