// Square-symmetric, translation-invariant representation on 3x3, 4x4, 5x5 tori.
// One entry per orbit, with unnormalized spin amplitudes inside shell().
#include <cstdint>
#include <cmath>
#include <cassert>
#include <vector>
#include <algorithm>
using I=uint32_t;
using Vec=std::vector<double>;
template<int n> struct Orbits {
    static constexpr int N=n*n;
    static constexpr I full=(I(1)<<N)-1;
    static constexpr I lo=full/((I(1)<<n)-1);
    std::vector<I> rep, num, nbr, opp, minus, wall;
    Vec norm;
    static I tx(I x){return ((x<<n)&full)|(x>>(N-n));}
    static I ty(I x){return ((x<<1)&(full^lo))|((x>>(n-1))&lo);}
    static I rot(I x){I y=0;for(int i=0;i<n;++i)for(int j=0;j<n;++j)y|=((x>>(i*n+j))&1)<<(j*n+n-1-i);return y;}
    static I flip(I x){I y=0;for(int i=0;i<n;++i)for(int j=0;j<n;++j)y|=((x>>(i*n+j))&1)<<(i*n+n-1-j);return y;}
    Orbits(){
        std::vector<I> index(full+1,~I(0));
        for(I x=0;x<=full;++x)if(index[x]==~I(0)){
            I ii=rep.size();rep.push_back(x);
            I count=0;
            for(int a=0;a<2;++a){
                I y=a?flip(x):x,save=y;
                for(int b=0;b<4;++b){
                    for(int i=0;i<n;++i){
                        for(int j=0;j<n;++j){
                            if(index[y]==~I(0)){index[y]=ii;++count;}else assert(index[y]==ii);
                            y=ty(y);
                        }
                        y=tx(y);
                    }
                    y=rot(y);
                }
                assert(y==save);
            }
            assert(count>0 && (8*N)%count==0);
            num.push_back(count);norm.push_back(std::sqrt(double(count)));
            minus.push_back(N-__builtin_popcount(x));
            wall.push_back(__builtin_popcount(x^tx(x))+__builtin_popcount(x^ty(x)));
        }
        nbr.reserve(N*rep.size());
        for(I x:rep){
            opp.push_back(index[x^full]);
            for(int j=0;j<N;++j)nbr.push_back(index[x^(I(1)<<j)]);
        }
        for(I i=0;i<rep.size();++i){
            I j=opp[i];
            assert(opp[j]==i && num[i]==num[j] && minus[i]+minus[j]==N && wall[i]==wall[j]);
        }
    }
    void observables(double *m,double *w,double *u){
        for(I i=0;i<rep.size();++i){m[i]=minus[i]; w[i]=wall[i];u[i]=norm[i];}
    }
    // S_j is the average of all products of j distinct spin flips.
    // A S_j = (N-j) S_{j+1} + j S_{j-1}.  Use S_{N-j}=C S_j for spin reversal C.
    void shell(const double *a,const double *v,double *out){
        const I d=rep.size();
        Vec prior(d,0.),cur(d),following(d),cc(d);
        for(I i=0;i<d;++i){
            cur[i]=v[i]/norm[i];
            out[i]=a[0]*cur[i];cc[i]=a[N]*cur[i];
        }
        for(int j=0;j<N/2;++j){
            double t=1./(N-j),l=a[j+1],r=(2*(j+1)==N)?0.:a[N-j-1];
            for(I i=0;i<d;++i){
                const I *p=nbr.data()+i*N;
                double v0=0.,v1=0.,v2=0.,v3=0.;
                int k=0;
                for(;k+3<N;k+=4){
                    v0+=cur[p[k]];v1+=cur[p[k+1]];v2+=cur[p[k+2]];v3+=cur[p[k+3]];
                }
                for(;k<N;++k)v0+=cur[p[k]];
                double z=((v0+v1)+(v2+v3)-j*prior[i])*t;
                following[i]=z;out[i]+=l*z;cc[i]+=r*z;
            }
            prior.swap(cur);cur.swap(following);
        }
        for(I i=0;i<d;++i)out[i]=(out[i]+cc[opp[i]])*norm[i];
    }
};
#define INTERFACE(n) \
    static Orbits<n>& instance##n(){static Orbits<n> inst;return inst;} \
    extern "C" int count##n(){return instance##n().rep.size();} \
    extern "C" void obs##n(double *m,double *w,double *u){instance##n().observables(m,w,u);} \
    extern "C" void apply##n(const double *a,const double *x,double *y){instance##n().shell(a,x,y);}
INTERFACE(3)
INTERFACE(4)
INTERFACE(5)
