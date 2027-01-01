"""Nonlinear ODE search for the isotropic zero-field pressure, with a 2D positive control.
q = w dp/dw, w = e^{2K}-1.  Look for sum_{monomials m} P_m(w) m(q, Dq, .., D^r q) = 0, D = w d/dw,
total degree <= T in the jet, deg P_m <= d, required on BOTH the hot (w=0) and cold (w=inf) germs.
Full column rank mod a prime excludes the equation over C (given the published series)."""
import sys, itertools
from fractions import Fraction as F
from math import comb
sys.dont_write_bytecode=True
import os; R=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..'))
sys.path[:0]=[R+'/research/dream',R+'/research']
import series_search as s
from check_coefficients import DATA, read_rows
P=(1<<61)-1
def res(a): a=F(a); return a.numerator%P*pow(a.denominator,-1,P)%P
def mul(a,b,N):
    c=[0]*N
    for i,x in enumerate(a[:N]):
        if x:
            for j,y in enumerate(b[:N-i]): c[i+j]=(c[i+j]+x*y)%P
    return c
def rank(M):
    M=[r[:] for r in M]; m,n=len(M),len(M[0]); i=0
    for j in range(n):
        k=next((k for k in range(i,m) if M[k][j]),None)
        if k is None: continue
        M[i],M[k]=M[k],M[i]; u=pow(M[i][j],-1,P); Mi=M[i]
        for k in range(i+1,m):
            c=M[k][j]*u%P
            if c:
                r=M[k]
                for l in range(j,n): r[l]=(r[l]-c*Mi[l])%P
        i+=1
    return i
def cubic():
    h=[res(x) for x in s.theta_w(s.HOT,46)]
    c=[res(F(3,2))]+[res(-x) for x in s.theta_w(s.COLD,64)[1:]]
    return h,c
def square(nh=47,nc=65):
    """Onsager: p=log(2cosh2K)-sum C(2l,l)^2/(4l) (kappa/4)^(2l), kappa=2 sinh2K/cosh^2 2K."""
    def inv(a,N):
        b=[pow(a[0],-1,P)]
        for n in range(1,N): b.append(-b[0]*sum(a[i]*b[n-i] for i in range(1,min(n,len(a)-1)+1))%P)
        return b
    def germ(ch,sh,shift,N): # ch,sh: polynomials with cosh2K=ch/(2e), sinh2K=sh/(2e); kappa=4 e sh/ch^2
        e=shift; k=mul(mul([4*x for x in e],sh,N),inv(mul(ch,ch,N),N),N)
        k2=mul(k,k,N); pw=[1]+[0]*(N-1); out=[0]*N
        for l in range(1,N):
            pw=mul(pw,k2,N)
            if not any(pw): break
            c=res(F(comb(2*l,l)**2,4*l*16**l)); out=[(a-c*b)%P for a,b in zip(out,pw)]
        # log(ch/ch0) via derivative
        ic=inv(ch,N); d=[(i+1)*ch[i+1]%P if i+1<len(ch) else 0 for i in range(N)]
        lg=mul(d,ic,N); return out,lg
    # hot, e=1+w: cosh=( (1+w)^2+1 )/(2(1+w)), sinh=((1+w)^2-1)/(2(1+w))
    N=nh+1; pad=lambda a:a+[0]*(N-len(a))
    o,lg=germ(pad([2,2,1]),pad([0,2,1]),pad([1,1]),N)
    q=[i*o[i]%P for i in range(N)]
    for i in range(1,N): q[i]=(q[i]+lg[i-1]-(-1)**(i-1))%P     # w d/dw[log ch - log(1+w)]
    h=q[:nh]
    # cold u=1/w: 1+w=(1+u)/u ; cosh=((1+u)^2+u^2)/(2u(1+u)); sinh=((1+u)^2-u^2)/(2u(1+u)); e=u(1+u)
    N=nc+1
    o,lg=germ(pad2([1,2,2],N),pad2([1,2],N),pad2([0,1,1],N),N)
    q=[-i*o[i]%P for i in range(N)]; q[0]=1                     # -u d/du[-log u]=1
    for i in range(1,N): q[i]=(q[i]-lg[i-1]+(-1)**(i-1))%P
    return h,q[:nc]
def pad2(a,N): return a+[0]*(N-len(a))
def columns(q,sign,r,T):
    N=len(q); jets=[[x*pow(sign*i,j,P)%P for i,x in enumerate(q)] for j in range(r+1)]
    out=[]
    for t in range(T+1):
        for m in itertools.combinations_with_replacement(range(r+1),t):
            a=[1]+[0]*(N-1)
            for j in m: a=mul(a,jets[j],N)
            out.append(a)
    return out
def nullity(germs,r,T,d):
    h,c=germs; A=columns(h,1,r,T); B=columns(c,-1,r,T); M=[]
    for n in range(len(h)): M.append([a[n-k] if n>=k else 0 for a in A for k in range(d+1)])
    for n in range(len(c)): M.append([b[n-(d-k)] if n>=d-k else 0 for b in B for k in range(d+1)])
    return len(M),len(M[0]),len(M[0])-rank(M)
if __name__=='__main__':
    s.extend_cold(read_rows(DATA))
    sq,cu=square(),cubic()
    print('square q hot (mod P) start',[x if x<P//2 else x-P for x in sq[0][:4]])
    print('model  order degree_in_jet  max_deg_in_w  unknowns/equations  nullity')
    for r,T in ((1,1),(2,1),(3,1),(4,1),(5,1),(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(4,2),(5,2)):
        nm=comb(T+r+1,r+1); d=max(0,(112-6)//nm-1)
        n0=next((e for e in range(d+1) if nullity(sq,r,T,e)[2]>0),None)
        eq,un,nu=nullity(cu,r,T,d)
        print(f'r={r} T={T}  2D control: first solution at w-degree {n0} ({None if n0 is None else nm*(n0+1)} unknowns) | 3D: d<={d}, {un}/{eq}, nullity {nu}',flush=True)
