// Count spin sets by cardinality and cut size on Z^3 / n D_3.
// clang++ -O3 -std=c++17 unified/fcc.cpp -o /tmp/ising-fcc
// /tmp/ising-fcc > unified/fcc_hist.csv
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <unordered_map>
#include <vector>

using Count = std::uint64_t;

void count_fcc(int n) {
    const int m = n*n*n, volume = 2*m, edges = 6*m;
    // Vertex ID = x+n*y+n^2*z+n^3*sheet. Every wrapping bond swaps sheets.
    std::vector<int> color(volume), index(volume);
    int size[2]={0,0};
    for(int v=0; v<volume; v++) {
        color[v]=(v%n + (v/n)%n + (v/(n*n))%n + n*(v/m))%2;
        index[v]=size[color[v]]++;
    }
    assert(size[0]==m && size[1]==m && m<32);
    std::vector<std::array<int,6>> adj(m);
    std::vector<int> degree(m,0);
    for(int v=0; v<volume; v++) if(color[v]==0) {
        int r=0;
        std::set<int> distinct;
        for(int step : {1,n,n*n}) for(int dir : {-1,1}) {
            int x=(v/step)%n, y=x+dir;
            int w=v+step*dir;
            if(y<0 || y>=n) w += -dir*n*step + (v<m ? m : -m);
            assert(0<=w && w<volume && color[w]==1);
            distinct.insert(w);
            adj[index[v]][r++]=index[w];
            degree[index[w]]++;
        }
        assert(distinct.size()==6);
    }
    for(int d : degree) assert(d==6);

    // Enumerate the first color in Gray order. Each flip changes six entries.
    // A base-32 digit b[r] counts vertices of color 1 with r down neighbors.
    std::unordered_map<Count,Count> profiles;
    std::vector<int> down(m,0);
    Count key=m;
    ++profiles[key];
    for(unsigned t=1; t<(1u<<m); t++) {
        int i=__builtin_ctz(t), delta=(((t^(t>>1))>>i)&1u) ? 1 : -1;
        for(int w : adj[i]) {
            key-=Count(1)<<(5*down[w]);
            down[w]+=delta;
            key+=Count(1)<<(5*down[w]);
        }
        ++profiles[key];
    }
    // Sum out the second color exactly. For each vertex, up contributes r
    // cut edges and down contributes 6-r cut edges and one extra down spin.
    using Row=std::array<Count,163>;
    std::vector<Row> hist(volume+1, Row{});
    for(const auto &p : profiles) {
        std::array<Row,28> dp{};
        int done=0, incidences=0;
        dp[0][0]=p.second;
        for(int r=0;r<=6;r++) {
            int b=(p.first>>(5*r))&31;
            incidences+=r*b;
            for(int j=0;j<b;j++) {
                for(int k=done;k>=0;k--) for(int a=6*done;a>=0;a--) {
                    auto c=dp[k][a];
                    if(c==0) continue;
                    dp[k][a]=0;
                    dp[k][a+r]+=c;
                    dp[k+1][a+6-r]+=c;
                }
                done++;
            }
        }
        assert(done==m && incidences%6==0);
        for(int k=0;k<=m;k++) for(int a=0;a<=edges;a++)
            hist[incidences/6+k][a]+=dp[k][a];
    }
    Count total=0;
    for(int k=0;k<=volume;k++) for(int a=0;a<=edges;a++) {
        Count c=hist[k][a];
        assert(c==hist[volume-k][a]);
        if(!c) continue;
        total+=c;
        std::printf("fcc,%d,%d,%d,%llu\n",n,k,a,(unsigned long long)c);
    }
    assert(total==(Count(1)<<volume));
    std::fprintf(stderr,"n=%d: %zu neighbor profiles, %llu spin states\n",n,profiles.size(),(unsigned long long)total);
}
// Independent ordinary cube enumeration for a check of the trace calculation.
void count_cube(int n) {
    const int m=n*n*n;
    std::vector<unsigned> mask(m,0);
    for(int i=0;i<m;i++) for(int step : {1,n,n*n}) for(int dir : {-1,1}) {
        int y=(i/step)%n+dir;
        int j=i+step*dir-((y<0 || y>=n)?n*dir*step:0);
        mask[i] |= 1u<<j;
    }
    std::array<std::array<Count,82>,28> hist{};
    int k=0, boundary=0;
    hist[0][0]=1;
    for(unsigned t=1;t<(1u<<m);t++) {
        int i=__builtin_ctz(t);
        unsigned gray=t^(t>>1);
        int neighbors=__builtin_popcount(gray&mask[i])*(n==2?2:1);
        int delta=((gray>>i)&1u)?1:-1;
        k+=delta;
        boundary+=delta*(6-2*neighbors);
        ++hist[k][boundary];
    }
    for(int i=0;i<=m;i++) for(int j=0;j<=3*m;j++) if(hist[i][j])
        std::printf("cube,%d,%d,%d,%llu\n",n,i,j,(unsigned long long)hist[i][j]);
}
int main() {
    std::puts("shape,n,down,boundary,count");
    count_fcc(2);
    count_fcc(3);
    count_cube(2);
    count_cube(3);
}
