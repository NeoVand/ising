// Full positive shifted traces, with integer endpoints.
// Requires unsigned __int128 (Clang or GCC).
#include <array>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <thread>
#include <vector>

using U = unsigned __int128;
using Weight = unsigned long long;
using Vec = std::vector<U>;
using Perm = std::vector<int>;
constexpr U LIMIT=U(1)<<107;
constexpr U UNIT=U(1)<<100;
constexpr Weight W=Weight(1)<<63;
std::array<Weight,1501> weights[2];

template<bool up> U mul(U v,Weight b) {
    // Divide the exact 191-bit product by 2^63. Both pieces fit.
    U top=(v>>63)*b;
    U low=U(Weight(v)&(W-1))*b;
    return top+((low+(up?(W-1):0))>>63);
}

struct Layer {
    const int n,A,N,Ki,hi;
    std::vector<Weight> diag[2];
    std::vector<Perm> move,point;
    int id(int x,int y) const { return (x+n)%n+n*((y+n)%n); }
    int permute(int s, const Perm &p) const {
        int r=0;
        while (s) {
            int i=__builtin_ctz(s);
            r |= 1<<p[i];
            s &= s-1;
        }
        return r;
    }


    Layer(int n,int Ki,int hi): n(n),A(n*n),N(1<<A),Ki(Ki),hi(hi),move(A,Perm(A)) {
        for(int w=0;w<A;++w) for(int i=0;i<A;++i)
            move[w][i]=id(i%n+w%n,i/n+w/n);
        for(int a:{-1,1}) for(int b:{-1,1}) for(int swap:{0,1}) {
            Perm p(A);
            for(int i=0;i<A;++i) {
                int x=a*(i%n), y=b*(i/n);
                p[i]=swap?id(y,x):id(x,y);
            }
            point.push_back(p);
        }

        for(auto &ds:diag)ds.resize(N);
        for(int s=0;s<N;++s) {
            int cuts=__builtin_popcount(s^permute(s,move[1]))+
                     __builtin_popcount(s^permute(s,move[n]));
            for(int side:{0,1})diag[side][s]=weights[side].at(Ki*cuts+hi*__builtin_popcount(s));
        }
    }

    template<bool up> void apply(Vec &v) const {
        Weight b=weights[up][2*Ki];
        const auto &d=diag[up];
        for(int i=0;i<N;++i)v[i]=mul<up>(v[i],d[i]);
        for(int s=1;s<N;s*=2)
            for(int start=0;start<N;start+=2*s)
                for(int i=start;i<start+s;++i) {
                    U p=v[i],q=v[i+s];
                    v[i]=p+mul<up>(q,b);
                    v[i+s]=q+mul<up>(p,b);
                }
        for(int i=0;i<N;++i) {
            v[i]=(mul<up>(v[i],d[i])+(up?3:0))>>2;
            if(v[i]>LIMIT)std::abort();
        }
    }
    // For one orbit under translations and D4, record the multiplicity
    // and each translated endpoint of the canonical representative.
    struct Orbit {int s, mult; Perm target;};
    std::vector<Orbit> orbits() const {
        std::vector<Orbit> orbits;
        std::vector<bool> seen(N,false);
        for(int s=0;s<N;++s) if(!seen[s]) {
            Orbit o{s,0,Perm(A)};
            for(int w=0;w<A;++w) {
                int t=permute(s,move[w]);
                o.target[w]=t;
                for(auto &p:point) {
                    int u=permute(t,p);
                    if(!seen[u]) {seen[u]=true; ++o.mult;}
                }
            }
            orbits.push_back(o);
        }
        int size=0;
        for(auto &o:orbits) size+=o.mult;
        if(size!=N) throw std::runtime_error("Incorrect orbit size");
        return orbits;
    }


    void traces(int threads) const {
        auto reps=orbits();
        std::vector<Vec> data(threads,Vec(A*6));
        auto job=[&](int k) {
            Vec x(N);
            for(size_t j=k;j<2*reps.size();j+=threads) {
                auto &o=reps[j/2];
                bool up=j%2;
                std::fill(x.begin(),x.end(),0);
                x[o.s]=UNIT;
                int row=up?3:0;
                for(int t=1;t<=4*n;++t) {
                    if(up)apply<true>(x);
                    else apply<false>(x);
                    if(t!=n && t!=2*n && t!=4*n)continue;
                    for(int w=0;w<A;++w) {
                        U v=0;
                        for(auto &p:point)v+=x[o.target[p[w]]];
                        data[k][A*row+w]+=o.mult*v;
                    }
                    ++row;
                }
            }
        };
        std::vector<std::thread> jobs;
        for(int k=0;k<threads;++k)jobs.emplace_back(job,k);
        for(auto &t:jobs)t.join();
        for(int w=0;w<A;++w) {
            std::printf("0.%02d,0.%d,%d,%zu,%d,%d",Ki,hi/10,n,reps.size(),w%n,w/n);
            for(int r=0;r<6;++r) {
                U total=0;
                for(auto &d:data)total+=d[A*r+w];
                std::printf(",%llx%016llx",Weight(total>>64),Weight(total));
            }
            std::puts("");
        }
        std::fflush(stdout);
    }
};

int main(int argc,char **argv) {
    int threads=argc==2?std::atoi(argv[1]):2;
    if(threads<1||threads>16)return 2;
    for(int i=0;i<=1500;++i) {
        auto &a=weights[0][i]; auto &b=weights[1][i];
        if(std::scanf("%llu%llu",&a,&b)!=2 || a>b || b>W || !a)return 3;
    }
    std::puts("K,h,n,orbits,x,y,L1,L2,L4,H1,H2,H4");
    for(auto k:std::array<std::pair<int,int>,3>{{{15,40},{18,30},{26,30}}})
        for(int n:{3,4})Layer(n,k.first,k.second).traces(threads);
}
