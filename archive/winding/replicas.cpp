// Winding probability from two independent ferromagnetic Ising samples.
// Compile with clang++ -O3 -pthread -std=c++17. No external libraries.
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
static constexpr double K=0.221654626;
static constexpr int chains=8;
struct Box {
    int n,N;
    double h;
    vector<array<int,3>> next;
    vector<double> prob;
    Box(int l, double g): n(l),N(l*l*l),h(g/pow(l,2.48)),next(N),prob(N+1) {
        for(int i=0;i<N;i++){
            int x=i%n, y=i/n%n, z=i/(n*n);
            next[i]={i+(x+1==n ? 1-n:1), i+n*(y+1==n ? 1-n:1),i+n*n*(z+1==n ? 1-n:1)};
        }
        for(int i=1;i<=N;i++) prob[i]=1/(1+exp(-2*h*i));
    }
};
struct Samples {
    const Box& b;
    mt19937_64 rng;
    vector<int> parent, parity, color;
    const double p=1-exp(-2*K), q=1-exp(-4*K);
    Samples(const Box& box, U seed): b(box),rng(seed),parent(b.N),parity(b.N),color(b.N) {}
    double uniform(){return (rng()>>11)*0x1.0p-53;}
    int root(int i) {
        while(parent[i]>=0) i=parent[i];
        return i;
    }
    void join(int i,int j){
        i=root(i);j=root(j);
        if(i==j) return;
        if(parent[i]>parent[j]) swap(i,j);
        parent[i]+=parent[j]; parent[j]=i;
    }
    // Swendsen-Wang at real h. The two possible colors of each FK
    // component have likelihoods proportional to exp(+-h |C|).
    void sweep(vector<int>& s){
        fill(parent.begin(),parent.end(),-1);
        for(int i=0;i<b.N;i++) for(int j:b.next[i])
            if(s[i]==s[j] && uniform()<p) join(i,j);
        for(int i=0;i<b.N;i++) if(parent[i]<0)
            color[i]=uniform()<b.prob[-parent[i]] ? 1:-1;
        for(int i=0;i<b.N;i++) s[i]=color[root(i)];
    }
    // parity[i] gives the sheet difference between i and its parent.
    // A contradiction is exactly a cycle crossing the z seam oddly.
    bool contradiction(int a,int c,int twist) {
        while(parent[a]>=0){twist^=parity[a]; a=parent[a];}
        while(parent[c]>=0){twist^=parity[c]; c=parent[c];}
        if(a==c) return twist!=0;
        if(parent[a]>parent[c]) swap(a,c);
        parent[a]+=parent[c]; parent[c]=a; parity[c]=twist;
        return false;
    }
    int winds(const vector<int>& s,const vector<int>& t){
        fill(parent.begin(),parent.end(),-1);
        for(int i=0;i<b.N;i++) if(s[i]!=t[i]){
            for(int j:b.next[i]) if(s[j]!=t[j] && s[i]==s[j] && uniform()<q){
                if(contradiction(i,j,i-j>=b.n*b.n)) return 1;
            }
        }
        return 0;
    }
};
void job(const Box& b,int warm,int steps,U seed,int id,array<long long,4>& out){
    Samples draw(b,seed);
    vector<int> s(b.N,1),t(b.N,id%2 ? -1:1);
    if(id>=4) for(int i=0;i<b.N;i++){
        s[i]=draw.uniform()<.5?1:-1; t[i]=draw.uniform()<.5?1:-1;
    }
    for(int l=-warm;l<steps;l++){
        draw.sweep(s);draw.sweep(t);
        if(l>=0){
            int obs=draw.winds(s,t);
            out[l>=steps/2]+=obs;
            out[2]+=draw.winds(s,t);
            for(int i=0;i<b.N;i++) out[3]+=s[i]+t[i];
        }
    }
}
int main(int argc,char**argv){
    // Geometry checks include all three wraparound edges.
    for(int n:{3,4,8,12,16,24,32}){
        Box box(n,1);
        for(int i=0;i<box.N;i++) for(int j=0;j<3;j++)
            if((i-box.next[i][j]>=n*n)!=(j==2 && i>=n*n*(n-1)))
                throw logic_error("seam indexing");
    }
    const int steps=argc>1?stoi(argv[1]):4096;
    const int warm=argc>2?stoi(argv[2]):512;
    const int maxn=argc>3?stoi(argv[3]):16;
    const U master=argc>4?stoull(argv[4]):314159265358979ULL;
    if(steps<2 || steps%2 || warm<0) throw invalid_argument("steps must be positive and even");
    printf("n,g,chain,warm,steps,seed,first,second,repeat,magnetization\n");
    for(int n:{3,4,8,12,16,24,32}) if(n<=maxn) for(int g:{0,1,2,4}){
        Box b(n,g);
        array<array<long long,4>,chains> res{};
        vector<thread> threads;
        U base=master+U(n*1000+g*10);
        for(int j=0;j<chains;j++)
            threads.emplace_back(job,cref(b),warm,steps,base+j,j,ref(res[j]));
        for(auto& th:threads) th.join();
        for(int j=0;j<chains;j++)
            printf("%d,%d,%d,%d,%d,%llu,%lld,%lld,%lld,%.10f\n",n,g,j,warm,steps,
                (unsigned long long)(base+j),res[j][0],res[j][1],res[j][2],
                double(res[j][3])/(2*b.N*steps));
        fflush(stdout);
    }
}
