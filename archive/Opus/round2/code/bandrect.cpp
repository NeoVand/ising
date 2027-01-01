// Lowest layer-transfer eigenvalue in every transverse momentum sector.
// clang++ -std=c++17 -O3 -march=native -pthread band.cpp -o band ; ./bandrect h lx ly  (lx x ly section)
// T = D^1/2 (tensor of [[e^K,e^-K],[e^-K,e^K]]) D^1/2. Output: n h a b w(q) residual
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
#include <functional>
#include <algorithm>
using namespace std; using V=vector<double>;
double K=.221654626; const int NT=8;
int n,ly,d; long N; V dg;
void par(function<void(long,long,int)> f){ if(N<1048576){f(0,N,0);return;} vector<thread> t;
  for(int i=0;i<NT;i++) t.emplace_back(f,N/NT*i,N/NT*(i+1),i); for(auto&x:t)x.join(); }
double dot(const V&a,const V&b){ double p[NT]={}; par([&](long l,long r,int t){double s=0;for(long i=l;i<r;i++)s+=a[i]*b[i];p[t]=s;}); double s=0;for(double x:p)s+=x;return s;}
void scale(V&a,double c){par([&](long l,long r,int){for(long i=l;i<r;i++)a[i]*=c;});}
void axpy(V&a,double c,const V&b){par([&](long l,long r,int){for(long i=l;i<r;i++)a[i]+=c*b[i];});}
void mulT(const V&a,V&b){ double p=exp(K),q=exp(-K);
  par([&](long l,long r,int){for(long i=l;i<r;i++)b[i]=dg[i]*a[i];});
  int lo=min(d,14); long B=1L<<lo; auto bf=[&](double&x,double&y){double u=x,v=y;x=p*u+q*v;y=q*u+p*v;};
  par([&](long l,long r,int){for(long k=l;k<r;k+=B)for(int s=0;s<lo;s++){long m=1L<<s;for(long u=k;u<k+B;u+=2*m)for(long i=u;i<u+m;i++)bf(b[i],b[i+m]);}});
  for(int s=lo;s<d;){ if(s+3<=d){ long m=1L<<s; par([&](long l,long r,int){for(long j=l/8;j<r/8;j++){long i=((j>>s)<<(s+3))|(j&(m-1)); double*x=&b[i];
        for(int e=0;e<3;e++)for(int g=0;g<8;g++)if(!(g>>e&1))bf(x[g*m],x[(g|1<<e)*m]);}}); s+=3; }
    else { long m=1L<<s; par([&](long l,long r,int){for(long j=l/2;j<r/2;j++){long i=((j>>s)<<(s+1))|(j&(m-1));bf(b[i],b[i|m]);}}); s++; } }
  par([&](long l,long r,int){for(long i=l;i<r;i++)b[i]*=dg[i];}); }
long shx(long i){long L=0;for(int y=0;y<ly;y++)L|=1L<<(y*n);long hi=L<<(n-1);return ((i&~hi)<<1)|((i&hi)>>(n-1));}
long shy(long i){return ((i<<n)&(N-1))|(i>>(d-n));}
void project(V&v,int a,int b,V&w){ // even part of momentum (a,b)
  par([&](long l,long r,int){ vector<double> c(d); for(int y=0;y<ly;y++)for(int x=0;x<n;x++)c[y*n+x]=cos(2*M_PI*((double)a*x/n+(double)b*y/ly))/d;
    for(long i=l;i<r;i++){double s=0;long k=i;for(int y=0;y<ly;y++){for(int x=0;x<n;x++){s+=c[y*n+x]*v[k];k=shx(k);}k=shy(k);}w[i]=s;}}); swap(v,w);} 
int main(int c,char**v){ if(getenv("ISING_K"))K=atof(getenv("ISING_K")); double h=atof(v[1]); int nmax=atoi(v[2]);
 n=nmax; ly=atoi(v[3]); { d=n*ly;N=1L<<d;dg.assign(N,0);
  par([&](long l,long r,int){for(long i=l;i<r;i++){int e=2*d-2*(__builtin_popcountl(i^shx(i))+__builtin_popcountl(i^shy(i)));dg[i]=exp(.5*(K*e+h*(d-2*__builtin_popcountl(i))));}});
  V p(N,1.),t(N),u(N); double lam=0; for(int it=0;it<200;it++){scale(p,1/sqrt(dot(p,p)));mulT(p,t);double l=dot(p,t);swap(p,t);if(fabs(l/lam-1)<1e-15&&it>20)break;lam=l;} scale(p,1/sqrt(dot(p,p)));
  mulT(p,t);lam=dot(p,t); printf("%d %g cyl %.15g\n",n,h,log(lam)/d);
  for(int a=0;a<=n/2;a++)for(int b=0;b<=ly/2;b++){ V f(N);
   par([&](long l,long r,int){for(long i=l;i<r;i++){double s=0;for(int y=0;y<ly;y++)for(int x=0;x<n;x++)s+=cos(2*M_PI*((double)a*x/n+(double)b*y/ly))*(((i>>(y*n+x))&1)?-1:1);f[i]=s*p[i];}});
   double mu=0,res=1; for(int it=0;it<90;it++){ if(it%4==0)project(f,a,b,u); axpy(f,-dot(f,p),p); scale(f,1/sqrt(dot(f,f))); mulT(f,t); double m=dot(f,t);
     double tt=dot(t,t); res=sqrt(fabs(tt-m*m))/m; swap(f,t); mu=m; if(res<1e-6)break; }
   printf("%d %g %d %d %.13g %.1e\n",n,h,a,b,log(lam/mu),res); fflush(stdout);} } }
