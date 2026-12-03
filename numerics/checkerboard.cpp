// Reference two-color heat-bath simulator. Output is a time-by-tag int8 array.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <random>
#include <vector>
struct Neighbors { int strong[2], sign[2], weak[2]; };
struct Rng {
    uint64_t state;
    uint64_t next() {
        uint64_t x = (state += UINT64_C(0x9e3779b97f4a7c15));
        x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
        x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
        return x^(x>>31);
    }
};
int main(int argc,char** argv) {
    if (argc!=10 && argc!=12) return 2;
    int L=std::atoi(argv[1]),defect=std::atoi(argv[4]),burn=std::atoi(argv[6]),steps=std::atoi(argv[7]);
    double K=std::atof(argv[2]),w=std::atof(argv[3]);
    unsigned seed=std::strtoul(argv[5],nullptr,10);
    if(L<4 || L%2 || K<0 || w<0 || steps<1 || burn<0) return 2;
    Rng rng{seed}; std::vector<int8_t> spin(L*L);
    std::vector<Neighbors> adj(L*L);
    std::array<std::vector<int>,2> layers;
    std::vector<int> tagged,rest;
    const bool density_study=argc==12;
    std::vector<int> tile_type(L*L/4,0);
    if(density_study) {
        const int rcount=std::atoi(argv[10]);
        if(rcount%2 || rcount<0 || rcount>int(tile_type.size())) return 2;
        std::vector<int> order(tile_type.size());
        std::iota(order.begin(),order.end(),0);
        std::mt19937 layout_rng(198411);
        if(std::atoi(argv[11])) std::shuffle(order.begin(),order.end(),layout_rng);
        for(int j=0;j<rcount;++j) tile_type[order[j]]=(j%2)?2:1;
    } else if(defect) { tile_type[0]=1; tile_type[1]=2; }
    for(int r=0;r<L;++r) for(int c=0;c<L;++c) {
        const int i=r*L+c;
        spin[i]=std::atoi(argv[8])?1:(rng.next()>>63 ? 1 : -1);
        int sr=r^1,sc=c^1;
        auto &n=adj[i];
        n.strong[0]=r*L+sc; n.strong[1]=sr*L+c;
        n.sign[0]=(r%2==0)?-1:1; n.sign[1]=1;
        const int type=tile_type[(r/2)*(L/2)+c/2];
        if((type==1&&r%2==0)||(type==2&&r%2==1)) n.sign[0]*=-1;
        n.weak[0]=r*L+(c+(c%2?1:-1)+L)%L;
        n.weak[1]=((r+(r%2?1:-1)+L)%L)*L+c;
        layers[(r+c)%2].push_back(i);
        if(density_study ? type!=0 : r<2&&c<4) tagged.push_back(i); else rest.push_back(i);
    }
    std::mt19937 tag_rng(seed+17);
    if(density_study) {
        std::shuffle(tagged.begin(),tagged.end(),tag_rng);
        if(tagged.size()>32) tagged.resize(32);
    }
    std::shuffle(rest.begin(),rest.end(),tag_rng);
    tagged.insert(tagged.end(),rest.begin(),rest.begin()+std::min(32,int(rest.size())));
    uint64_t threshold[3][3];
    for(int a=0;a<3;++a) for(int b=0;b<3;++b) {
        double field=(2*a-2)*K+(2*b-2)*w;
        threshold[a][b]=uint64_t(std::ldexp(1/(1+std::exp(-2*field)),53));
    }
    std::ofstream out(argv[9],std::ios::binary);
    if(!out) return 3;
    for(int step=-burn;step<steps;++step) {
        for(const auto &layer:layers) for(int i:layer) {
            const auto &n=adj[i];
            int a=(2+n.sign[0]*spin[n.strong[0]]+n.sign[1]*spin[n.strong[1]])/2;
            int b=(2+spin[n.weak[0]]+spin[n.weak[1]])/2;
            spin[i]=((rng.next()>>11)<threshold[a][b])?1:-1;
        }
        if(step>=0) for(int i:tagged) out.put(static_cast<char>(spin[i]));
    }
    return out ? 0 : 4;
}
