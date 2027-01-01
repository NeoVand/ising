// counts N[j][b]: j flipped sites with b broken bonds, j<=5, on a x b x c torus (sides>=3)
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
int main(int c,char**v){int A=atoi(v[1]),B=atoi(v[2]),C=atoi(v[3]),N=A*B*C;vector<unsigned long long> nb(N,0);auto I=[&](int x,int y,int z){return ((z+C)%C*B+(y+B)%B)*A+(x+A)%A;};
 for(int z=0;z<C;z++)for(int y=0;y<B;y++)for(int x=0;x<A;x++)for(int j:{I(x+1,y,z),I(x-1,y,z),I(x,y+1,z),I(x,y-1,z),I(x,y,z+1),I(x,y,z-1)})nb[I(x,y,z)]|=1ull<<j;
 map<pair<int,int>,long long> H; auto rec=[&](auto&f,int s,int j,unsigned long long m,int e)->void{H[{j,6*j-2*e}]++;if(j==5)return;for(int i=s;i<N;i++)f(f,i+1,j+1,m|1ull<<i,e+__builtin_popcountll(nb[i]&m));};rec(rec,0,0,0,0);
 for(auto&[k,n]:H)printf("%d %d %lld\n",k.first,k.second,n);}
