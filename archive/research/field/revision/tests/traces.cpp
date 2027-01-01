// All shifted traces on n=3,4 layers, with no spectral truncation.
// Build with c++ -std=c++17 -O3 -ffp-contract=off -pthread traces.cpp -o traces
// Feed the 1,501 hexadecimal weights from weights.py to stdin.
// Output is CSV. Argument 1 sets the number of worker threads (default 2).
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <vector>

std::array<double,1501> weights{};
using Vec = std::vector<double>;
using Perm = std::vector<int>;

double dot(const Vec &a, const Vec &b) {
    // Pairwise accumulation for well-normalized Perron projections.
    std::array<double, 128> work{};
    for (size_t i=0;i<a.size();++i) work[i%work.size()] += a[i]*b[i];
    return std::accumulate(work.begin(),work.end(),0.);
}

struct Layer {
    const int n, A, N;
    const double K,h,b;
    Vec diag, perron;
    double l0=1, residual=0;
    std::vector<Perm> move, point;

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

    Layer(int n, int Ki, int hi) :
        n(n), A(n*n), N(1<<A), K(Ki/100.), h(hi/100.), b(weights.at(2*Ki)),
        diag(N),perron(N,1/std::sqrt(double(N))),move(A,Perm(A)) {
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
        for(int s=0;s<N;++s) {
            int W = __builtin_popcount(s^permute(s,move[1])) +
                    __builtin_popcount(s^permute(s,move[n]));
            diag[s]=weights.at(Ki*W+hi*__builtin_popcount(s));
        }

        // Positive power iteration. The scalar exp((3K+h) A) is omitted.
        for(int j=0;j<100;++j) {
            Vec v=perron;
            apply(v);
            l0=dot(perron,v);
            double norm=std::sqrt(dot(v,v));
            residual=0;
            for(int s=0;s<N;++s) {
                residual=std::max(residual,std::abs(v[s]/(perron[s]*l0)-1));
                perron[s]=v[s]/norm;
            }
            if(residual<1e-13) break;
        }
        if(!(residual<1e-12)) throw std::runtime_error("Perron iteration failed");
    }

    void apply(Vec &v) const {
        for(int i=0;i<N;++i) v[i]*=diag[i];
        // Tensor product of the two-state vertical kernels.
        for(int s=1;s<N;s*=2)
            for(int start=0;start<N;start+=2*s)
                for(int i=start;i<start+s;++i) {
                    double p=v[i],q=v[i+s];
                    v[i]=p+b*q;
                    v[i+s]=q+b*p;
                }
        for(int i=0;i<N;++i) v[i]*=diag[i];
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
        // Each job writes only to its own output. Accumulation order
        // is independent of the number of workers.
        std::vector<Vec> data(reps.size(),Vec(A*6));
        auto job=[&](int k) {
            Vec x(N);
            for(size_t j=k;j<reps.size();j+=threads) {
                auto &o=reps[j];
                // The direct (all-positive) and deflated evaluations
                // share neither powers nor accumulators.
                for(bool centered:{false,true}) {
                    std::fill(x.begin(),x.end(),0);
                    x[o.s]=1;
                    int row=centered?3:0;
                    for(int t=1;t<=4*n;++t) {
                        apply(x);
                        double a=centered?dot(x,perron):0;
                        for(int i=0;i<N;++i) x[i]=(centered?x[i]-a*perron[i]:x[i])/l0;
                        if(t!=n && t!=2*n && t!=4*n) continue;
                        // Averaging over the group rotates/reflects the
                        // shift. Counting a fixed shift at the canonical
                        // state would give an incorrect orbit reduction.
                        for(int w=0;w<A;++w) {
                            double v=0;
                            for(auto &p:point) v+=x[o.target[p[w]]];
                            data[j][A*row+w]=(o.mult/8.)*v;
                        }
                        ++row;
                    }
                }
            }
        };
        std::vector<std::thread> jobs;
        for(int k=0;k<threads;++k) jobs.emplace_back(job,k);
        for(auto &t:jobs)t.join();
        auto total=[&](int i) {
            // A depth-ten sum even on n=4. All the uncentered
            // products and sums are nonnegative.
            std::array<double,1024> values{};
            for(size_t j=0;j<reps.size();++j) values.at(j)=data[j][i];
            for(int j=512;j>0;j/=2)
                for(int k=0;k<j;++k) values[k]+=values[k+j];
            return values[0];
        };
        for(int w=0;w<A;++w) {
            std::printf("%.2f,%.1f,%d,%zu,%d,%d,%.17g,%.4g",K,h,n,reps.size(),w%n,w/n,
                        3*K+h+std::log(l0)/A,residual);
            std::printf(",%a",l0);
            for(int row=0;row<6;++row) std::printf(",%a",total(A*row+w));
            std::puts("");
        }
        std::fflush(stdout);
    }
};

int main(int argc,char **argv) {
    int threads=argc==2?std::atoi(argv[1]):2;
    if(threads<1 || threads>16) return 2;
    for(double &v:weights)
        if(std::scanf("%la",&v)!=1 || v<=0 || v>1) return 3;
    std::puts("K,h,n,orbits,x,y,pcyl,perron_residual,scale,Zn,Z2n,Z4n,Un,U2n,U4n");
    for(auto k:std::array<std::pair<int,int>,3>{{{15,40},{18,30},{26,30}}})
        for(int n:{3,4}) Layer(n,k.first,k.second).traces(threads);
}
