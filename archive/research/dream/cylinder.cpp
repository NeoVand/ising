// Positive-vector upper certificate for an infinite 5x5 Ising cylinder.
// clang++ -O3 -std=c++17 cylinder.cpp -o cylinder
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cassert>
using U = std::uint64_t;
constexpr int L = 5, area = L*L;
constexpr unsigned states = 1u << area;
constexpr U scale = 1ull << 29;
constexpr U num = 42069, den = 65536;
constexpr U up(U x) { return (x*num + den-1)/den; }
constexpr U bound(){
    U x=scale;
    for(int i=0;i<area;i++){
        if(x>(UINT64_MAX-den)/num) return UINT64_MAX;
        x+=up(x);
    }
    return x;
}
static_assert(bound() < (UINT64_MAX-den)/num);
static_assert(bound() < (UINT64_MAX-scale)/1000);

int main(){
    // D = q^(number of disagreeing horizontal and vertical layer edges/2).
    // Row and column directions are cyclic. Each has an even mismatch count.
    U power[area+1];
    power[0]=scale;
    for(int i=1;i<=area;i++) power[i]=up(power[i-1]);
    std::vector<unsigned char> index(states);
    std::vector<U> v(states), y(states);
    const unsigned mask = (states-1)/((1u<<L)-1);
    for(unsigned a=0; a<states; a++){
        unsigned b=((a<<1)&(states-1)&~mask)|((a>>(L-1))&mask);
        unsigned c=((a<<L)&(states-1))|(a>>(area-L));
        unsigned m=__builtin_popcount(a^b)+__builtin_popcount(a^c);
        assert(m%2==0);
        index[a]=m/2;
        v[a]=power[m/2];
    }
    // Normalizing the probe is arbitrary. The final ratio is the certificate.
    for(int iter=1;iter<=16;iter++){
        for(unsigned a=0; a<states; a++) {
            U z=v[a];
            for(int i=0;i<index[a];i++) z=up(z);
            y[a]=z;
        }
        for(unsigned bit=1;bit<states;bit<<=1){
            for(unsigned base=0;base<states;base+=bit*2){
                for(unsigned j=base;j<base+bit;j++){
                    U x=y[j], z=y[j+bit];
                    y[j]=x+up(z);
                    y[j+bit]=z+up(x);
                }
            }
        }
        U maximum=0, rate=0;
        for(unsigned a=0; a<states; a++){
            U z=y[a];
            for(int i=0;i<index[a];i++) z=up(z);
            y[a]=z;
            maximum=std::max(maximum,z);
            rate=std::max(rate,(1000*z+v[a]-1)/v[a]);
        }
        std::cout<<iter<<" "<<maximum<<" "<<rate<<std::endl;
        // ceil(maximum/scale) is a convenient integer divisor, used only
        // to choose the next positive probe.
        const U div=(maximum+scale-1)/scale;
        for(unsigned a=0;a<states;a++) v[a]=(y[a]+div-1)/div;
    }
}
