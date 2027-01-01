// Independent check of the 5x5 (or n x n) spin-channel numbers, and the magnetisation of the levels.
// Full 2^N space, no symmetry reduction. Lanczos started from the centred spin vector: its spectral measure gives E_j and f_j.
// usage: false_vacuum n K h steps
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <thread>
#include <functional>
using namespace std; typedef vector<double> V; int n,N; size_t S; double K,h; V D; const int TH=8;
void par(function<void(size_t,size_t)> f){vector<thread> t; for(int i=0;i<TH;i++) t.emplace_back(f,S/TH*i,S/TH*(i+1)); for(auto&x:t)x.join();}
double dot(const V&a,const V&b){vector<double> r(TH,0.); vector<thread> t; for(int i=0;i<TH;i++) t.emplace_back([&,i]{long double s=0; for(size_t k=S/TH*i;k<S/TH*(i+1);k++) s+=(long double)a[k]*b[k]; r[i]=s;}); for(auto&x:t)x.join(); double s=0; for(double x:r)s+=x; return s;}
void act(const V&a,V&b){ double e=exp(-2*K); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++) b[k]=a[k]*D[k];});
  for(int i=0;i<N;i++){ size_t m=size_t(1)<<i; // pairs differing in bit i, indexed by j in [0,S/2)
    vector<thread> t; for(int q=0;q<TH;q++) t.emplace_back([&,q]{ for(size_t j=S/2/TH*q;j<S/2/TH*(q+1);j++){ size_t k=((j>>i)<<(i+1))|(j&(m-1)); double x=b[k],y=b[k|m]; b[k]=x+e*y; b[k|m]=y+e*x; }}); for(auto&x:t)x.join(); }
  par([&](size_t l,size_t r){for(size_t k=l;k<r;k++) b[k]*=D[k];}); }
int main(int c,char**v){ n=atoi(v[1]);N=n*n;S=size_t(1)<<N;K=atof(v[2]);h=atof(v[3]);int M=atoi(v[4]); D.resize(S);
  par([&](size_t l,size_t r){for(size_t s=l;s<r;s++){int W=0,m=0;for(int x=0;x<n;x++)for(int y=0;y<n;y++){int a=s>>(n*x+y)&1;m+=a;W+=a^(s>>(n*((x+1)%n)+y)&1);W+=a^(s>>(n*x+(y+1)%n)&1);}D[s]=exp(-K*W-h*m);}});
  auto mag=[&](size_t s){return 1-2.*__builtin_popcountll(s)/N;};
  V g(S),w(S); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)g[k]=D[k];}); double la=0; for(int i=0;i<200;i++){act(g,w);double x=sqrt(dot(w,w)); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)g[k]=w[k]/x;}); if(fabs(x/la-1)<1e-15&&i>40)break; la=x;}
  V F(S); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)F[k]=mag(k)*g[k];}); double M0=dot(g,F); V p(S),u(S),o(S,0.); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)u[k]=F[k]-M0*g[k];}); double nv=dot(u,u),be=0; double nn=sqrt(nv);
  printf("# n=%d K=%.17g h=%g M0=%.10f var*N=%.12f loglam+(3K+h)N=%.10f\n",n,K,h,M0,nv*N,log(la)+(3*K+h)*N);
  par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)u[k]/=nn;});
  for(int i=0;i<M;i++){ act(u,w); double z=dot(g,w),al=0; par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)w[k]-=z*g[k];}); al=dot(u,w); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)w[k]-=al*u[k]+be*o[k];}); z=dot(g,w); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)w[k]-=z*g[k];}); printf("%.17g %.17g\n",al/la,be/la); be=sqrt(dot(w,w)); swap(o,u); par([&](size_t l,size_t r){for(size_t k=l;k<r;k++)u[k]=w[k]/be;}); }
}
