// Independent 5x5 check. Project one defect through powers of the
// centered transfer operator and resolve all 25 translates at the end.
#include <array>
#include <cmath>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <thread>
#include <stdexcept>
#include <cstdlib>

using Vec=std::vector<double>;
constexpr int N=1<<25;
constexpr int tile=1<<13;
int workers=2;
template<class Func> void parallel(int n,Func f) {
    std::vector<std::thread> pool;
    for(int thread=0;thread<workers;++thread)
        pool.emplace_back(f,n*thread/workers,n*(thread+1)/workers,thread);
    for(auto &t:pool)t.join();
}
double dot(const Vec& x,const Vec& y) {
    std::vector<double> values(workers);
    parallel(N,[&](int lo,int hi,int j) {
        std::array<double,2048> buf{};
        for(int s=lo;s<hi;++s) buf[s%2048]+=x[s]*y[s];
        // Pairwise reduce the block sums.
        for(int m=1024;m>0;m/=2) for(int k=0;k<m;++k) buf[k]+=buf[k+m];
        values[j]=buf[0];
    });
    double r=0;
    for(auto v:values)r+=v;
    return r;
}
void run(double K,double h) {
    Vec D(N), x(N), g(N);
    double b=std::exp(-2*K);
    parallel(N,[&](int lo,int hi,int) {
        int right=0;
        for(int j=4;j<25;j+=5) right|=1<<j;
        for(int s=lo;s<hi;++s) {
            int tx=((s&~right)<<1)|((s&right)>>4);
            int ty=((s<<5)&(N-1))|(s>>20);
            int W=__builtin_popcount(s^tx)+__builtin_popcount(s^ty);
            D[s]=std::exp(-K*W-h*__builtin_popcount(s));
        }
    });
    auto multiply=[&] {
        parallel(N/tile,[&](int lo,int hi,int) {
            for(int j=lo*tile;j<hi*tile;j+=tile) {
                for(int i=j;i<j+tile;++i) x[i]*=D[i];
                for(int step=1;step<tile;step*=2)
                    for(int a=j;a<j+tile;a+=2*step)
                        for(int i=a;i<a+step;++i) {
                            double p=x[i],q=x[i+step];
                            x[i]=p+b*q; x[i+step]=b*p+q;
                        }
            }
        });
        for(int step=tile;step<N;step*=2) {
            parallel(N/(2*tile),[&](int lo,int hi,int) {
                for(int j=lo*tile;j<hi*tile;j+=tile) {
                    int a=j+j/step*step;
                    for(int i=a;i<a+tile;++i) {
                        double p=x[i],q=x[i+step];
                        x[i]=p+b*q; x[i+step]=b*p+q;
                    }
                }
            });
        }
        parallel(N,[&](int lo,int hi,int) {
            for(int i=lo;i<hi;++i)x[i]*=D[i];
        });
    };

    x[0]=1.0;
    double l0=0,err=0;
    for(int j=0;j<36;++j) {
        g=x;
        multiply();
        l0=std::sqrt(dot(x,x));
        std::vector<double> residuals(workers);
        parallel(N,[&](int lo,int hi,int w) {
            double r=0;
            for(int i=lo;i<hi;++i) {
                x[i]/=l0;
                r=std::max(r,std::abs(x[i]/g[i]-1));
            }
            residuals[w]=r;
        });
        err=*std::max_element(residuals.begin(),residuals.end());
        if(err<2e-13)break;
    }
    if(!(err<1e-11))throw std::runtime_error("Perron projection did not converge");
    x.swap(g);
    std::fill(x.begin(),x.end(),0);
    x[1]=1;
    std::array<double,25> prev{};
    double scale=1;
    constexpr double tau=6.28318530717958647692528676656;
    for(int t=1;t<=20;++t) {
        multiply();
        double c=dot(x,g);
        parallel(N,[&](int lo,int hi,int) {
            for(int i=lo;i<hi;++i)x[i]-=c*g[i];
        });
        double norm=std::sqrt(dot(x,x));
        parallel(N,[&](int lo,int hi,int) {
            for(int i=lo;i<hi;++i)x[i]/=norm;
        });
        scale=norm/l0;
        for(int a=0;a<=2;++a)for(int b=0;b<=a;++b) {
            double r=0;
            for(int s=0;s<25;++s)
                r+=std::cos(tau*((a*(s%5)+b*(s/5))%5)/5)*x[1<<s];
            if(!(r>0)) throw std::runtime_error("Autocorrelation lost precision");
            int k=5*a+b;
            if(t>=8)
                std::printf("%.2f,%.1f,%d,%d,%d,%.17g,%.4g,%.16g\n",K,h,t,a,b,
                            3*K+h+std::log(l0)/25,err,-std::log(scale*r/prev[k]));
            prev[k]=r;
        }
        std::fflush(stdout);
    }
}
int main(int argc,char**argv) {
    if(argc==2)workers=std::atoi(argv[1]);
    if(workers<1 || workers>16)return 2;
    std::puts("K,h,t,a,b,pcyl,perron_residual,gap");
    run(.15,.4);run(.18,.3);run(.26,.3);
}
