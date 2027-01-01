"""Onsager-shaped formulas: p - log2 - n log cosh K = c*log R(z) - (c)*sum_n W_n X(z)^n/n, z=tanh^2 K,
R=(1-z)^a (1+z)^b (1+3z)^g, W_n = closed-walk counts of a 3D lattice (i.e. c*log-Mahler measure
of 1-kappa*structure function). Solve for the 'modulus' X(z) exactly and test whether it is rational.
2D control: square-lattice walks must give a rational X for Onsager's prefactor."""
import sys, os
from fractions import Fraction as F
from math import comb
from multiprocessing import Pool
sys.dont_write_bytecode=True
R=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..')); sys.path[:0]=[R+'/research/dream',R+'/research']
import series_search as s
P=(1<<61)-1; N=24
res=lambda a:F(a).numerator%P*pow(F(a).denominator,-1,P)%P
def mul(a,b):
    c=[0]*N
    for i,x in enumerate(a):
        if x:
            for j in range(N-i): c[i+j]+=x*b[j]
    return [x%P for x in c]
def walks():
    sc=[comb(2*l,l)*sum(comb(l,j)**2*comb(2*j,j) for j in range(l+1)) for l in range(N)]
    bcc=[comb(2*l,l)**3 for l in range(N)]
    dia=[sum(comb(l,j)**2*comb(2*j,j)*comb(2*l-2*j,l-j) for j in range(l+1)) for l in range(N)]
    # fcc number: coefficients of (diamond - 4)^n
    fcc=[sum(comb(n,j)*(-4)**(n-j)*dia[j] for j in range(n+1)) for n in range(N)]
    sq=[comb(2*l,l)**2 for l in range(N)]
    return dict(sc=sc,bcc=bcc,diamond=dia,fcc=fcc,square=sq)
def revert(L):   # inverse of L=l1 X+..., l1!=0, by Newton-free iteration
    i1=pow(L[1],-1,P); g=[0]*N; g[1]=i1
    pw=None
    for n in range(2,N):
        # coefficient n of L(g) with current g
        t=[0]*N; p=g[:]
        for k in range(1,n+1):
            t[n]=(t[n]+L[k]*p[n])%P
            if k<n: p=mul(p,g)
        g[n]=(-t[n]*i1)%P
    return g
def compose(f,x):
    r=[0]*N
    for k in range(N-1,-1,-1):
        r=mul(r,x); r[0]=(r[0]+f[k])%P
    return r
def ratdeg(X):  # smallest d with a [d/d] rational fit through all N coefficients, d<=10 leaves >=3 checks
    d=10; M=[[X[n-k] if n>=k else 0 for k in range(d+1)] for n in range(d+1,N)]
    m=[r[:] for r in M]; i=0
    for j in range(d+1):
        k=next((k for k in range(i,len(m)) if m[k][j]),None)
        if k is None: return True
        m[i],m[k]=m[k],m[i]; u=pow(m[i][j],-1,P)
        for k in range(i+1,len(m)):
            c=m[k][j]*u%P
            if c: m[k]=[(x-c*y)%P for x,y in zip(m[k],m[i])]
        i+=1
    return False
W=walks()
LOG={r:[0]+[res(F(-(-r)**n,n)) for n in range(1,N)] for r in (-1,1,3)}  # log(1+r z)
SQ=None
def square_regular():
    # p-log2-2 log cosh K for the square lattice, in z=v^2, from Onsager
    # cosh2K=(1+z)/(1-z), kappa^2=4 sinh^2/cosh^4=16 z(1-z)^2/(1+z)^4, cosh^2K=1/(1-z)
    N1=[0,16]+[0]*(N-2); a=mul(N1,mul([1,P-1]+[0]*(N-2),[1,P-1]+[0]*(N-2)))
    inv=[1]+[0]*(N-1); one=[(-1)**n%P for n in range(N)]
    for _ in range(4): inv=mul(inv,one)
    k2=mul(a,inv); f=[0]+[res(F(-comb(2*l,l)**2,4*l*16**l)) for l in range(1,N)]
    o=compose(f,k2); return [(o[n]+LOG[1][n])%P for n in range(N)]   # log cosh2K - log cosh^2K = log(1+z)
def job(t):
    lat,c,model=t; f=REG[model]; ci=pow(res(c),-1,P)
    G=revert([0]+[res(F(W[lat][n],n)) for n in range(1,N)]) if W[lat][1] else None
    if G is None: return (t,0,[])   # fcc: W_1=0, handled through diamond (affine shift of the same function)
    hits=[];cnt=0
    H=[F(i,2) for i in range(-8,9)] if c!=F(1,4) else [F(i) for i in range(-8,9)]
    Gs=[F(i) for i in range(-3,4)] if c!=F(1,4) else [F(i) for i in range(-8,9,2)]
    for a in H:
        for b in H:
            for g in ([F(0)] if model=='square' else Gs):
                x=[(res(a)*LOG[-1][n]+res(b)*LOG[1][n]+res(g)*LOG[3][n]-ci*f[n])%P for n in range(N)]
                cnt+=1
                if not any(x): continue
                if ratdeg(compose(G,x)): hits.append((str(a),str(b),str(g)))
    return (t,cnt,hits)
REG={'cubic':[0]+[res(x) for x in s.HOT[1:N]],'square':square_regular()}
if __name__=='__main__':
    assert len(REG['cubic'])==N, len(REG['cubic'])
    T=[(l,F(c),'square') for l in ('square',) for c in ('1/4','1/2','1')]+[(l,F(c),'cubic') for l in ('sc','bcc','diamond') for c in ('1/4','1/2','3/4','1','3/2')]
    with Pool(8) as p:
        for t,cnt,h in p.imap_unordered(job,T): print(t[2],'walks',t[0],'c =',t[1],'prefactors tried',cnt,'rational moduli:',h,flush=True)
