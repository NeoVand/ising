// Independent p_F(3): 54-site torus Z^3/3D_3 as Tr(S T^3) on the 18-site section {(x,y): lattice (3,3),(3,-3)},
// S = shift by (3,0). No bipartite trick (the manuscript's fcc.cpp uses one). clang++ -std=c++17 -O3 -march=native -pthread
#include <cmath>
#include <cstdio>
#include <vector>
#include <thread>
#include <mutex>
using namespace std; const long double K=.221654626L; const int d=18; const int N=1<<d;
int id(int x,int y){ // canonical cell: y mod 3 with x shifted by 3 per wrap, x mod 6
  int w=(y>=0?y/3:-((2-y)/3)); y-=3*w; x-=3*w; x=((x%6)+6)%6; return y*6+x; }
int main(){ int px[18],py[18],s3[18],T[18][18]; for(int y=0;y<3;y++)for(int x=0;x<6;x++){int i=y*6+x;px[i]=id(x+1,y);py[i]=id(x,y+1);s3[i]=id(x+3,y);for(int k=0;k<18;k++)T[k][i]=id(x+k%6,y+k/6);}
 auto perm=[&](int a,const int*p){int b=0;for(int i=0;i<d;i++)if(a>>i&1)b|=1<<p[i];return b;};
 vector<int> rep,orb; vector<char> seen(N,0); for(int a=0;a<N;a++)if(!seen[a]){int c=0;for(int k=0;k<18;k++){int b=perm(a,T[k]);if(!seen[b]){seen[b]=1;c++;}}rep.push_back(a);orb.push_back(c);}
 fprintf(stderr,"orbits %zu\n",rep.size());
 for(double h:{.1,.25,.5,1.}){ vector<double> D(N); for(int a=0;a<N;a++){int e=2*d-2*(__builtin_popcount(a^perm(a,px))+__builtin_popcount(a^perm(a,py)));D[a]=exp((double)(K*(e-36)+h*(-2.*__builtin_popcount(a))));}
  double q=exp(-2*(double)K); vector<long double> part(10,0); vector<thread> th; for(int t=0;t<10;t++)th.emplace_back([&,t]{ vector<double> v(N); for(size_t r=t;r<rep.size();r+=10){ fill(v.begin(),v.end(),0.); v[rep[r]]=1; for(int k=0;k<3;k++){ if(k)for(int a=0;a<N;a++)v[a]*=D[a]; for(int s=0;s<d;s++){int m=1<<s;for(int u=0;u<N;u+=2*m)for(int i=u;i<u+m;i++){double x=v[i],y=v[i+m];v[i]=x+q*y;v[i+m]=q*x+y;}} } part[t]+=(long double)orb[r]*D[rep[r]]*v[perm(rep[r],s3)]; }}); for(auto&x:th)x.join(); long double z=0;for(auto x:part)z+=x;
  printf("h=%.2f p_F(3)=%.15Lf\n",h,3*K+(long double)h+logl(z)/54); fflush(stdout);} }
