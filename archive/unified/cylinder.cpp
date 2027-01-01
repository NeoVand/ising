// Leading layer eigenvalues without storing the transfer matrix.
// clang++ -std=c++17 -O3 -pthread unified/cylinder.cpp -o tmp/cylinder
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <thread>
#include <vector>
using V=std::vector<double>;
constexpr double K=.221654626;
constexpr int threads=8;
struct Layer {
    int n,d,N,mask;
    V diag;
    template<class F> void each(F f) const {
        int nt=N>1000000?threads:1;
        std::thread workers[threads];
        for(int i=1;i<nt;i++) workers[i]=std::thread(f,i,nt);
        f(0,nt);
        for(int i=1;i<nt;i++) workers[i].join();
    }
    Layer(int side,double h):n(side),d(n*n),N(1<<d),mask(N-1),diag(N) {
        int left=0;
        for(int j=0;j<n;j++) left|=1<<(j*n);
        each([&](int id,int nt){
            for(int i=id*N/nt;i<(id+1)*N/nt;i++){
                int x=((i<<1)&(mask^left)) | ((i>>(n-1))&left);
                int y=((i<<n)&mask) | (i>>(d-n));
                int e=2*d-2*(__builtin_popcount(i^x)+__builtin_popcount(i^y));
                diag[i]=std::exp(.5*(K*e+h*(d-2*__builtin_popcount(i))));
            }
        });
    }
    double dot(const V&a,const V&b) const {
        double piece[threads]={};
        each([&](int id,int nt){
            double acc=0;
            for(int k=id*N/nt;k<(id+1)*N/nt;k+=256){
                double s=0;
                for(int i=k;i<std::min(k+256,(id+1)*N/nt);i++) s+=a[i]*b[i];
                acc+=s;
            }
            piece[id]=acc;
        });
        double res=0;
        for(double x:piece) res+=x;
        return res;
    }
    void step(const V& a,V&b) const {
        double p=std::exp(K),q=std::exp(-K);
        each([&](int id,int nt){
            int end=(id+1)*N/nt;
            for(int i=id*N/nt;i<end;i++) b[i]=diag[i]*a[i];
        });
        // Tile the low bits to retain locality, partition high-bit pairs by index.
        int tile=1<<std::min(d,13);
        each([&](int id,int nt){
            for(int k=id*N/nt;k<(id+1)*N/nt;k+=tile)
                for(int r=1;r<tile;r*=2) for(int u=k;u<k+tile;u+=2*r){
                    for(int i=u;i<u+r;i++){
                        double x=b[i],y=b[i+r];
                        b[i]=p*x+q*y; b[i+r]=q*x+p*y;
                    }
                }
        });
        for(int r=tile;r<N;r*=2){
            each([&](int id,int nt){
                for(int j=id*N/(2*nt);j<(id+1)*N/(2*nt);j+=tile){
                    int k=j+(j/r)*r;
                    for(int i=k;i<k+tile;i++){
                        double x=b[i],y=b[i+r];
                        b[i]=p*x+q*y; b[i+r]=q*x+p*y;
                    }
                }
            });
        }
        each([&](int id,int nt){
            for(int i=id*N/nt;i<(id+1)*N/nt;i++) b[i]*=diag[i];
        });
    }
    void subtract(V&x,double c,const V&y) const {
        each([&](int id,int nt){
            for(int i=id*N/nt;i<(id+1)*N/nt;i++) x[i]-=c*y[i];
        });
    }
    double power(V&x,const V*ground,double tolerance,int&iters,double&res) const {
        V z(N);
        if(ground) subtract(x,dot(x,*ground),*ground);
        for(iters=1;iters<=120;iters++){
            double inv=1/std::sqrt(dot(x,x));
            each([&](int id,int nt){
                for(int i=id*N/nt;i<(id+1)*N/nt;i++) x[i]*=inv;
            });
            step(x,z);
            double val=dot(x,z);
            if(iters%3==0){
                subtract(z,val,x);
                res=std::sqrt(dot(z,z))/val;
                if(res<tolerance) return val;
                subtract(z,-val,x);
            }
            if(ground) subtract(z,dot(z,*ground),*ground);
            x.swap(z);
        }
        throw std::runtime_error("nonconvergence");
    }
};
int main(int argc,char**argv){
    int maxn=argc>1?std::atoi(argv[1]):5;
    if(maxn<2 || maxn>5) return 1;
    printf("n h p_cylinder gap steps0 steps1 residual0 residual1\n");
    for(double h:{.25,.5,1.,.1}) for(int n=2;n<=maxn;n++){
        Layer a(n,h);
        V f(a.diag),g(a.N);
        int i,j;double r,s;
        double u=a.power(f,nullptr,3e-13,i,r);
        // The layer spin sum times the Perron vector has nonzero
        // projection onto the second eigenspace by the FKG argument.
        for(int k=0;k<a.N;k++) g[k]=(a.d-2*__builtin_popcount(k))*f[k];
        double v=a.power(g,&f,1e-9,j,s);
        printf("%d %.2f %.15f %.12f %d %d %.3g %.3g\n",n,h,std::log(u)/a.d,std::log(u/v),i,j,r,s);
        std::fflush(stdout);
    }
}

