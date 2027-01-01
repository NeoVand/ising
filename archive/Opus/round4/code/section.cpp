// Rectangular a x b periodic section of the cubic Ising model: lowest gaps in every momentum sector, by Lanczos with full
// reorthogonalisation, plus (d<=16) the exact traces Tr T^4 and Tr T^8 through symmetry orbits.
// clang++ -std=c++17 -O3 -march=native -pthread section.cpp -o section ; ./section K h a b threads [levels]
// output lines: cyl <log lambda0 / ab> ; gap ka kb g1 g2 residual ; tr4/tr8 log of centred traces 1+U(4), 1+U(8)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <complex>
#include <thread>
#include <vector>
#include <functional>
#include <algorithm>
using namespace std; using C=complex<double>; using V=vector<double>;
int A,B,d,NT; long N; double K,h; V dg;
template<class F> void par(F f){ if(NT==1||N<65536){f(0L,N);return;} vector<thread>t; for(int i=0;i<NT;i++)t.emplace_back(f,N/NT*i,i==NT-1?N:N/NT*(i+1)); for(auto&x:t)x.join(); }
double q; // e^{-2K}
void butterfly(double*b){ int lo=min(d,13); long BL=1L<<lo;
  par([&](long l,long r){ l=l/BL*BL; r=r/BL*BL; for(long k=l;k<r;k+=BL)for(int s=0;s<lo;s++){long m=1L<<s;for(long u=k;u<k+BL;u+=2*m)for(long i=u;i<u+m;i++){double x=b[i],y=b[i+m];b[i]=x+q*y;b[i+m]=q*x+y;}}});
  for(int s=lo;s<d;s++){long m=1L<<s; par([&](long l,long r){for(long j=l/2;j<r/2;j++){long i=((j>>s)<<(s+1))|(j&(m-1));double x=b[i],y=b[i|m];b[i]=x+q*y;b[i|m]=q*x+y;}});} }
void T(const V&a,V&b){ par([&](long l,long r){for(long i=l;i<r;i++)b[i]=dg[i]*a[i];}); butterfly(b.data()); par([&](long l,long r){for(long i=l;i<r;i++)b[i]*=dg[i];}); }
long rx(long i){ long L=0;for(int y=0;y<B;y++)L|=1L<<(y*A); long hi=L<<(A-1); return ((i&~hi)<<1)|((i&hi)>>(A-1)); }
long ry(long i){ return ((i<<A)&(N-1))|(i>>(d-A)); }
double dot(const V&a,const V&b){ vector<double>p(NT+1,0); if(NT==1||N<65536){double s=0;for(long i=0;i<N;i++)s+=a[i]*b[i];return s;}
  vector<thread>t; for(int k=0;k<NT;k++)t.emplace_back([&,k]{double s=0;long r=k==NT-1?N:N/NT*(k+1);for(long i=N/NT*k;i<r;i++)s+=a[i]*b[i];p[k]=s;}); for(auto&x:t)x.join(); double s=0;for(double x:p)s+=x;return s; }
// projection on cos-part of momentum (ka,kb): real symmetric projector commuting with T (keeps even combinations of +-k)
void proj(const V&v,V&w,int ka,int kb){ vector<double>c(d); double nm=((2*ka)%A||(2*kb)%B)?2.:1.; /* cos-part of k and -k: factor 2 makes it idempotent */ for(int y=0;y<B;y++)for(int x=0;x<A;x++)c[y*A+x]=cos(2*M_PI*(double(ka*x)/A+double(kb*y)/B))*nm/d;
  par([&](long l,long r){for(long i=l;i<r;i++){double s=0;long t=i;for(int y=0;y<B;y++){for(int x=0;x<A;x++){s+=c[y*A+x]*v[t];t=rx(t);}t=ry(t);}w[i]=s;}}); }
int main(int c,char**v){ K=atof(v[1]);h=atof(v[2]);A=atoi(v[3]);B=atoi(v[4]);NT=atoi(v[5]);int want=c>6?atoi(v[6]):2; int every=c>7?atoi(v[7]):5; /* second levels need every=1 */d=A*B;N=1L<<d;q=exp(-2*K);dg.resize(N);
  double top=2*K*d+h*d; par([&](long l,long r){for(long i=l;i<r;i++){int e=__builtin_popcountl(i^rx(i))+__builtin_popcountl(i^ry(i));int m=__builtin_popcountl(i);dg[i]=exp(-K*e-h*m);}});
  // energy: in-layer 2dK-2K e, field h(d-2m); split half each side; vertical factor e^{Kd} * prod(1 or q)
  auto lan=[&](int ka,int kb,const V*per,vector<double>&ev,V*vec,int kmax,double&res){ vector<V>Q; V x(N),y(N); 
    par([&](long l,long r){for(long i=l;i<r;i++){unsigned long z=i*0x9E3779B97F4A7C15UL;z^=z>>29;z*=0xBF58476D1CE4E5B9UL;z^=z>>32;x[i]=dg[i]*(1+((z&0xffff)/65536.-.5))*(1+__builtin_popcountl(i));if(ka||kb)x[i]*=1+(i&1)*3+((i>>1)&1);}});
    auto clean=[&](V&w){ if(per){proj(w,y,ka,kb);w.swap(y);} if(per){double s=dot(w,*per);par([&](long l,long r){for(long i=l;i<r;i++)w[i]-=s*(*per)[i];});} };
    if(!(ka||kb)){proj(x,y,0,0);x.swap(y);} clean(x); double n=sqrt(dot(x,x)); par([&](long l,long r){for(long i=l;i<r;i++)x[i]/=n;}); vector<double>al,be; Q.push_back(x);
    vector<double>old; for(int k=0;;k++){ V w(N); T(Q[k],w); if(per){ if(d<=20||k%every==every-1)clean(w); else {double s=dot(w,*per);par([&](long l,long r){for(long i=l;i<r;i++)w[i]-=s*(*per)[i];});} } double a=dot(w,Q[k]); al.push_back(a);
      for(int pass=0;pass<2;pass++)for(auto&u:Q){double s=dot(w,u);par([&](long l,long r){for(long i=l;i<r;i++)w[i]-=s*u[i];});}
      double b=sqrt(dot(w,w)); int m=al.size(); // eigenvalues of tridiagonal by bisection-free Jacobi-ish QL
      vector<double>D=al,E(be);E.push_back(0); vector<vector<double>>Z(m,vector<double>(m,0));for(int i=0;i<m;i++)Z[i][i]=1;
      for(int l=0;l<m;l++){int it=0;while(1){int j=l;for(;j<m-1;j++){double dd=fabs(D[j])+fabs(D[j+1]);if(fabs(E[j])<1e-17*dd)break;}if(j==l||it++>60)break;double g=(D[l+1]-D[l])/(2*E[l]),r=hypot(g,1);g=D[j]-D[l]+E[l]/(g+copysign(r,g));double s=1,cc=1,p=0;int i=j-1;for(;i>=l;i--){double f=s*E[i],bb=cc*E[i];r=hypot(f,g);E[i+1]=r;if(r==0){D[i+1]-=p;E[j]=0;break;}s=f/r;cc=g/r;g=D[i+1]-p;r=(D[i]-g)*s+2*cc*bb;p=s*r;D[i+1]=g+p;g=cc*r-bb;for(int z=0;z<m;z++){f=Z[z][i+1];Z[z][i+1]=s*Z[z][i]+cc*f;Z[z][i]=cc*Z[z][i]-s*f;}}if(r==0&&i>=l)continue;D[l]-=p;E[l]=g;E[j]=0;}}
      vector<int>o(m);for(int i=0;i<m;i++)o[i]=i;sort(o.begin(),o.end(),[&](int i,int j){return D[i]>D[j];}); bool ok=m>=min(want+2,6)&&old.size()>=(size_t)want; res=0; for(int i=0;i<want&&i<m;i++){double e=b*fabs(Z[m-1][o[i]])/fabs(D[o[i]]);res=max(res,e);} ok=ok&&res<2e-8; old.assign(m,0);for(int i=0;i<m;i++)old[i]=D[o[i]];
      if(ok||m>=kmax||b<1e-14*fabs(old[0])){ ev=old; if(vec){vec->assign(N,0);for(int i=0;i<m;i++){double z=Z[i][o[0]];par([&](long l,long r){for(long t=l;t<r;t++)(*vec)[t]+=z*Q[i][t];});}double n=sqrt(dot(*vec,*vec));for(auto&t:*vec)t/=n;} return; }
      be.push_back(b); par([&](long l,long r){for(long i=l;i<r;i++)w[i]/=b;}); Q.push_back(move(w)); } };
  vector<double>ev; V per; double res; int w0=want; want=1; lan(0,0,nullptr,ev,&per,40,res); want=w0; double l0=ev[0]; printf("cyl %.16f res %.1e\n",(log(l0)+top+K*d)/d,res);
  for(int kb=0;kb<=B/2;kb++)for(int ka=0;ka<=A/2;ka++){ if(A==B&&ka<kb)continue; vector<double>e; lan(ka,kb,&per,e,nullptr,38,res); printf("gap %d %d",ka,kb); for(int i=0;i<want;i++)printf(" %.12f",-log(e[i]/l0)); printf(" res %.1e\n",res); fflush(stdout);} 
  if(d<=16){ vector<char>seen(N,0); double t4=0,t8=0; vector<long>rep;vector<int>wt; for(long i=0;i<N;i++)if(!seen[i]){int w=0;vector<long>st{i};seen[i]=1;while(st.size()){long s=st.back();st.pop_back();w++; long r1=0; if(A==B)for(int y=0;y<B;y++)for(int x=0;x<A;x++)if(s>>(y*A+x)&1)r1|=1L<<(x*A+y); else; if(A!=B)r1=s; long r2=0;for(int y=0;y<B;y++)for(int x=0;x<A;x++)if(s>>(y*A+x)&1)r2|=1L<<(y*A+(A-1-x)); long r3=0;for(int y=0;y<B;y++)for(int x=0;x<A;x++)if(s>>(y*A+x)&1)r3|=1L<<((B-1-y)*A+x); for(long z:{rx(s),ry(s),r1,r2,r3})if(!seen[z]){seen[z]=1;st.push_back(z);}} rep.push_back(i);wt.push_back(w);} 
    int nt=NT;NT=1; vector<thread>t; vector<double>s4(nt,0),s8(nt,0); for(int k=0;k<nt;k++)t.emplace_back([&,k]{V x(N),y(N);for(size_t j=k;j<rep.size();j+=nt){fill(x.begin(),x.end(),0);x[rep[j]]=1;double cr=per[rep[j]];for(int p=1;p<=4;p++){T(x,y);x.swap(y);for(auto&u:x)u/=l0; if(p==2||p==4){double s=0,c2=0;for(long i=0;i<N;i++){double u=x[i]-cr*per[i];s+=u*u;} (p==2?s4:s8)[k]+=wt[j]*s; }}}}); for(auto&x:t)x.join(); for(int k=0;k<nt;k++){t4+=s4[k];t8+=s8[k];} printf("U4 %.12e\nU8 %.12e\norbits %zu\n",t4,t8,rep.size()); }
}
