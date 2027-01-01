// Simultaneous winding at fixed field. Derived from shape.cpp.
// Build with clang++ -std=c++17 -O3 -pthread joint.cpp -o /tmp/ising_joint
// Run /tmp/ising_joint > joint.csv. No external libraries.
#include <array>
#include <vector>
#include <cstdint>
#include <cmath>
#include <cstdio>
#include <algorithm>
#include <thread>
#include <random>
#include <stdexcept>
using namespace std;
using U = uint64_t;
static constexpr double K=.221654626, h=.10;
static constexpr int chains=16, warm=1024;
// More pairs on the two largest cubes to resolve rare joint events.
static constexpr int retained(int n){ return 32768*(n==7?16:n==6?8:1); }
static constexpr int obs=12;
using Counts=array<int,obs>;
// Bits 0,1,2 record x,y,z. Bits 3,4,5 record x+y,x+z,y+z modulo 2.
// Bit 6 records x+y+z. Each linear functional is evaluated BEFORE taking the union of events.
constexpr int event_bits(int v){
    const int x=v&1, y=(v>>1)&1, z=(v>>2)&1;
    return v|((x^y)<<3)|((x^z)<<4)|((y^z)<<5)|((x^y^z)<<6);
}
struct Box {
    int n,N;
    vector<array<int,3>> next;
    vector<double> prob;
    Box(int l): n(l),N(l*l*l),next(N),prob(N+1) {
        for(int i=0;i<N;i++) for(int j=0,d=1;j<3;j++,d*=n){
            int t=(i/d)%n;
            next[i][j]=i+d*(t==n-1?1-n:1);
            if((next[i][j]<i)!=(t==n-1)) throw logic_error("seam indexing");
        }
        for(int i=1;i<=N;i++) prob[i]=1/(1+exp(-2*h*i));
    }
};
struct Sample {
    const Box& b;
    mt19937_64 rng;
    vector<int> parent, parity, color;
    const double p=1-exp(-2*K), q=1-exp(-4*K);
    Sample(const Box& box,U seed): b(box),rng(seed),parent(b.N,-1),parity(b.N),color(b.N) {}
    double uniform(){return (rng()>>11)*0x1.0p-53;}
    int root(int i){
        while(parent[i]>=0) i=parent[i];
        return i;
    }
    void join(int i,int j){
        i=root(i);j=root(j);
        if(i==j) return;
        if(parent[i]>parent[j]) swap(i,j);
        parent[i]+=parent[j]; parent[j]=i;
    }
    void sweep(vector<int>& s){
        fill(parent.begin(),parent.end(),-1);
        for(int i=0;i<b.N;i++) for(int j:b.next[i])
            if(s[i]==s[j] && uniform()<p) join(i,j);
        for(int i=0;i<b.N;i++) if(parent[i]<0)
            color[i]=uniform()<b.prob[-parent[i]]?1:-1;
        for(int i=0;i<b.N;i++) s[i]=color[root(i)];
    }
    // parity[u] is the 3-bit seam crossing from u to its parent.
    // On closing a cycle return all six linear winding indicators.
    int edge(int u,int v,int mask){
        while(parent[u]>=0){mask^=parity[u];u=parent[u];}
        while(parent[v]>=0){mask^=parity[v];v=parent[v];}
        if(u==v) return event_bits(mask);
        if(parent[u]>parent[v]) swap(u,v);
        parent[u]+=parent[v]; parent[v]=u; parity[v]=mask;
        return 0;
    }
    int winds(const vector<int>& s,const vector<int>& t){
        fill(parent.begin(),parent.end(),-1);
        int pattern=0;
        for(int i=0;i<b.N;i++) if(s[i]!=t[i]) for(int a=0;a<3;a++){
            int j=b.next[i][a];
            if(s[j]!=t[j] && s[i]==s[j] && uniform()<q)
                pattern|=edge(i,j,j<i ? 1<<a : 0);
        }
        return pattern;
    }
};
void job(const Box& b,U seed,int id,array<Counts,2>& result){
    int steps=retained(b.n);
    Sample a(b,seed),c(b,seed+1),bond(b,seed+2);
    vector<int> s(b.N,1),t(b.N,id%2?-1:1);
    if(id>=chains/2) for(int i=0;i<b.N;i++){
        s[i]=a.uniform()<.5?1:-1;
        t[i]=c.uniform()<.5?1:-1;
    }
    for(int l=-warm;l<steps;l++){
        a.sweep(s); c.sweep(t);
        if(l<0) continue;
        int mask=bond.winds(s,t);
        auto& r=result[l>=steps/2];
        for(int j=0;j<6;j++) r[j]+=(mask>>j)&1;
        r[6]+=(mask&3)==3; r[7]+=(mask&5)==5; r[8]+=(mask&6)==6;
        r[9]+=(mask&7)!=0; r[10]+=(mask&7)==7; r[11]+=(mask>>6)&1;
    }
}
void check(const Box& b){
    // Lifted coordinate lines, then paths crossing two seams alternately.
    for(int a=0;a<3;a++) for(int c=a;c<3;c++){
        Sample x(b,0);
        int at=0,bits=0;
        for(int i=0;i<b.n;i++) for(int j=0;j<(a==c?1:2);j++){
            int axis=j?c:a, to=b.next[at][axis];
            bits|=x.edge(at,to,to<at?1<<axis:0);
            at=to;
        }
        if(at!=0 || bits!=event_bits((1<<a)|(1<<c)))
            throw logic_error("axis or diagonal winding");
    }
    // Two separate closing cycles must retain a previous odd x+y test.
    Sample x(b,0);
    int acc=0;
    for(int axis:{0,1}){
        int at=0;
        for(int i=0;i<b.n;i++){
            int to=b.next[at][axis];
            acc|=x.edge(at,to,to<at?1<<axis:0);
            at=to;
        }
    }
    if(acc!=(event_bits(1)|event_bits(2)) || !(acc&8) || !(acc&64) || (event_bits(3)&64) || !(event_bits(7)&64))
        throw logic_error("multiple cycles");
}
int main(){
    printf("n,K,h,chain,seed_s,seed_t,seed_bonds,warm,half,steps,x,y,z,xor_xy,xor_xz,xor_yz,both_xy,both_xz,both_yz,any,triple,xor_xyz\n");
    for(int n:{3,4,5,6,7}){
        int steps=retained(n);
        Box b(n);
        check(b);
        U base=56801288341000ULL+n*1000;
        array<array<Counts,2>,chains> res{};
        vector<thread> threads;
        for(int j=0;j<chains;j++)
            threads.emplace_back(job,cref(b),base+3*j,j,ref(res[j]));
        for(auto& th:threads) th.join();
        for(int j=0;j<chains;j++) for(int k=0;k<2;k++){
            auto seed=(unsigned long long)(base+3*j);
            printf("%d,%.9f,%.2f,%d,%llu,%llu,%llu,%d,%d,%d",n,K,h,j,
                   seed,seed+1,seed+2,warm,k,steps/2);
            for(int item:res[j][k]) printf(",%d",item);
            printf("\n");
        }
        fflush(stdout);
    }
}
