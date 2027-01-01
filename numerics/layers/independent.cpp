// Translation sector only. Apply the vertical product on all 2^25 masks.
// This code does not link orbit.cpp and uses no spin-flip-shell recurrence.
#include <vector>
#include <cmath>
#include <cstdint>
#include <cassert>
#include <algorithm>
static constexpr int n=5,N=25,L=1<<N;
using U=uint32_t;
static std::vector<U> rep,idx(L,~0u);
static std::vector<double> amp(L),scale,mag,diag,bond;
static constexpr U low=(L-1)/31;
extern "C" int prepare(double K,double h){
    if(rep.empty())for(U x=0;x<L;x++)if(idx[x]==~0u){
        U r=rep.size(),cnt=0,y=x;
        for(int a=0;a<5;a++){
            for(int b=0;b<5;b++){
                if(idx[y]==~0u){idx[y]=r;cnt++;}
                assert(idx[y]==r);
                y=((y&~low)>>1)|((y&low)<<4);
            }
            y=(y>>5)|((y&31)<<20);
        }
        assert(cnt==1||cnt==5||cnt==25);
        int ss=0,bonds=0;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++){
            auto spin=[&](int a,int b){return 2*int((x>>(5*(a%5)+(b%5)))&1u)-1;};
            ss+=spin(i,j);
            bonds+=spin(i,j)*(spin(i+1,j)+spin(i,j+1));
        }
        rep.push_back(x);scale.push_back(std::sqrt(double(cnt)));
        mag.push_back(ss/5.);
        bond.push_back(bonds);
    }
    diag.resize(rep.size());
    for(int i=0;i<rep.size();++i)
        diag[i]=std::exp(.5*(K*(bond[i]-50)+h*(mag[i]*5-25)));
    return rep.size();
}
extern "C" void getspin(double *s){std::copy(mag.begin(),mag.end(),s);}
static void pair2(double * __restrict a,double * __restrict b,int len,double c){
    for(int k=0;k<len;k++){
        double x=a[k],y=b[k];
        a[k]=x+c*y;b[k]=y+c*x;
    }
}
extern "C" double apply5(const double *x,double *z,double c,int check){
    int d=rep.size();
    for(int i=0;i<d;++i)z[i]=x[i]*diag[i]/scale[i];
    for(int i=0;i<L;++i)amp[i]=z[idx[i]];
    constexpr int B=1<<13, chunk=16;
    for(int i=0;i<L;i+=B)
        for(int j=1;j<B;j*=2)
            for(int k=i;k<i+B;k+=j*2)
                pair2(&amp[k],&amp[k+j],j,c);
    // Pair higher coordinates in groups to bound the live working set.
    for(int start=B;start<L;start*=chunk)
        for(int i=0;i<L;i+=start*chunk)
            for(int k=0;k<start;k+=512)
                for(int j=1;j<chunk;j*=2)
                    for(int p=0;p<chunk;p+=j*2)
                        for(int t=p;t<p+j;++t)
                            pair2(&amp[i+t*start+k],&amp[i+(t+j)*start+k],512,c);
    for(int i=0;i<d;++i)z[i]=amp[rep[i]]*scale[i]*diag[i];
    if(!check)return 0.;
    double resid=0.,err=0.;
    for(int i=0;i<L;++i){
        U a=idx[i];
        double val=amp[i]*diag[a];
        double e=val-z[a]/scale[a];
        resid+=val*val;
        err+=e*e;
    }
    return std::sqrt(err/resid);
}
// Expectation of a point-group operation in translation-orbit coordinates.
extern "C" double symmetry(const double *x,int kind){
    double a=0.;
    for(int t=0;t<rep.size();t++){
        U in=rep[t],out=0;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int dest=kind==0?(j*n+4-i):((4-i)*n+j);
            out|=((in>>(i*n+j))&1)<<dest;
        }
        a+=x[t]*x[idx[out]];
    }
    return a;
}
