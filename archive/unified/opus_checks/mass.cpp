// Bulk mass at K=.221654626 and field h from zero-momentum layer correlations.
// Checkerboard heat bath, L^3 periodic. clang++ -std=c++17 -O3 -march=native -pthread mass.cpp -o mass
// ./mass h L sweeps(per thread) ; prints per-thread connected C(k), k=0..6
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <thread>
#include <vector>
#include <mutex>
using namespace std;
struct R{uint64_t s[4];R(uint64_t x){for(auto&a:s){x+=0x9e3779b97f4a7c15ULL;uint64_t z=x;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;a=z^(z>>31);}}
 static uint64_t r(uint64_t x,int k){return(x<<k)|(x>>(64-k));}
 uint64_t operator()(){uint64_t q=r(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=r(s[3],45);return q;}};
mutex mu;
void run(double h,int L,long S,int id){ const double K=.221654626; R g(777000+id); int N=L*L*L; vector<int8_t> s(N,1); vector<int> nb(6*N); vector<int> ord;
 auto I=[&](int x,int y,int z){return ((z+L)%L*L+(y+L)%L)*L+(x+L)%L;};
 for(int z=0;z<L;z++)for(int y=0;y<L;y++)for(int x=0;x<L;x++){int i=I(x,y,z);int*q=&nb[6*i];q[0]=I(x+1,y,z);q[1]=I(x-1,y,z);q[2]=I(x,y+1,z);q[3]=I(x,y-1,z);q[4]=I(x,y,z+1);q[5]=I(x,y,z-1);}
 for(int c=0;c<2;c++)for(int i=0;i<N;i++)if(((i%L)+(i/L%L)+(i/L/L))%2==c)ord.push_back(i);
 uint32_t P[7];for(int k=0;k<=6;k++)P[k]=(uint32_t)(4294967295.0/(1+exp(-2*(K*(2*k-6)+h))));
 vector<double> C(7,0); double M=0; vector<int> l(L);
 // improved estimator is unnecessary: correlation length < 1
 long cnt=0; for(long t=-200;t<S;t++){ uint64_t w=0;int have=0;
  for(int i:ord){int*q=&nb[6*i];int u=(s[q[0]]+s[q[1]]+s[q[2]]+s[q[3]]+s[q[4]]+s[q[5]]+6)/2; if(!have){w=g();have=2;} s[i]=((uint32_t)w<P[u])?1:-1;w>>=32;have--; }
  if(t<0)continue; for(int ax=0;ax<3;ax++){ fill(l.begin(),l.end(),0); int m=0;
    for(int z=0,i=0;z<L;z++)for(int y=0;y<L;y++)for(int x=0;x<L;x++,i++)l[ax==0?x:ax==1?y:z]+=s[i];
    for(int a=0;a<L;a++)m+=l[a]; M+=m; for(int k=0;k<7;k++){long c=0;for(int a=0;a<L;a++)c+=(long)l[a]*l[(a+k)%L];C[k]+=c;} cnt++; } }
 double mean=M/cnt/L; lock_guard<mutex> _(mu); printf("%d",id); for(int k=0;k<7;k++)printf(" %.10g",(C[k]/cnt/L-mean*mean)/(L*L)); printf(" %.12g\n",mean/(L*L)); fflush(stdout);}
int main(int c,char**v){double h=atof(v[1]);int L=atoi(v[2]);long S=atol(v[3]);for(int b=0;b<4;b++){vector<thread>t;for(int i=0;i<10;i++)t.emplace_back(run,h,L,S,b*10+i);for(auto&x:t)x.join();}}
