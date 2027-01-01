"""Which graphs do the closures count?  Exact order-by-order test with a random symmetric zero-diagonal kernel lam*g on 4 sites.
Weights (deg even >=4, connected, loopless): product kappa_deg / (l! prod m_ij!), positions summed independently (repeats allowed; g(i,i)=0).
Compared: order-8 quartic coefficient of S1, S2 with explicit sums over the three quartic topologies on 4 vertices."""
import numpy as np, itertools
from fractions import Fraction as Q
from math import factorial
n=4; order=9; rng=np.random.default_rng(3); g=np.zeros((n,n),object)
for i in range(n):
    for j in range(i): g[i,j]=g[j,i]=Q(int(rng.integers(-5,9)),7)
# truncated power series in lam with matrix coefficients
Z=lambda:[np.full((n,n),Q(0),object) for _ in range(order+1)]
def mul(a,b): 
    c=Z()
    for i in range(order+1):
        for j in range(order+1-i): c[i+j]=c[i+j]+a[i].dot(b[j])
    return c
def had(a,b):
    c=Z()
    for i in range(order+1):
        for j in range(order+1-i): c[i+j]=c[i+j]+a[i]*b[j]
    return c
add=lambda a,b,s=1:[x+s*y for x,y in zip(a,b)]; sc=lambda a,s:[s*x for x in a]
I=Z(); I[0]=np.array([[Q(int(i==j)) for j in range(n)] for i in range(n)],object); tr=lambda a:[sum(x[i,i] for i in range(n)) for x in a]
diag=lambda a:[x*I[0] for x in a]; summ=lambda a:[x.sum() for x in a]
A=Z(); A[1]=g.copy()
def geo(X):  # (1-X)^-1
    r=I; 
    for _ in range(order): r=add(I,mul(X,r))
    return r
def logm(X): # log(1-X) trace
    p=X; t=[Q(0)]*(order+1)
    for j in range(1,order+1): t=[u-v/j for u,v in zip(t,tr(p))]; p=mul(p,X)
    return t
def closure(kind):
    J=A
    for _ in range(order):
        J3=had(had(J,J),J)
        if kind=='S1': S=add(sc(J3,Q(2,3)),diag(J),-1)
        else:
            B=had(J,J); D=geo(sc(B,-1)); S=add(add(sc(had(J,D),Q(-2)),sc(J3,Q(4,3)),-1),diag(J))
        J=mul(geo(mul(A,S)),A)
    X=mul(A,S); R=geo(X); W=[Q(-1,2)*u-Q(1,2)*v for u,v in zip(logm(X),tr(add(R,I,-1)))]
    J2=had(J,J); J4=summ(had(J2,J2)); d2=tr(had(J,J))
    if kind=='S1': ph=[-Q(1,4)*u+Q(1,12)*v for u,v in zip(d2,J4)]
    else: ph=[-Q(1,2)*u+Q(1,4)*v-Q(1,6)*w for u,v,w in zip(logm(sc(J2,-1)),d2,J4)]
    return [u+v for u,v in zip(W,ph)]
def quartic(ell,links):  # by multiplicity pattern
    pairs=list(itertools.combinations(range(ell),2)); out={}
    def rec(i,left,deg,m):
        if i==len(pairs):
            if left==0 and all(d==4 for d in deg):
                comp={0}
                for _ in range(ell):
                    for (a,b),x in zip(pairs,m):
                        if x and (a in comp or b in comp): comp|={a,b}
                if len(comp)==ell:
                    w=Q((-2)**ell,factorial(ell)); 
                    for x in m: w/=factorial(x)
                    s=Q(0)
                    for pos in itertools.product(range(n),repeat=ell):
                        t=Q(1)
                        for (a,b),x in zip(pairs,m):
                            if x: t*=g[pos[a],pos[b]]**x
                            if t==0: break
                        s+=t
                    key=tuple(sorted(x for x in m if x)); out[key]=out.get(key,Q(0))+w*s
            return
        for x in range(min(left,4)+1):
            a,b=pairs[i]; d=list(deg); d[a]+=x; d[b]+=x
            if d[a]<=4 and d[b]<=4: rec(i+1,left-x,d,m+[x])
    rec(0,links,[0]*ell,[]); return out
w1,w2=closure('S1'),closure('S2'); q={2*l:quartic(l,2*l) for l in (2,3,4)}
for L in (4,6,8):
    tot=sum(q[L].values()); print(f'{L} links, quartic graphs by link multiplicities:',{k:str(v) for k,v in q[L].items()})
    print(f'   S1 coefficient {w1[L]}   S2 coefficient {w2[L]}   all quartic {tot}   S1-all={w1[L]-tot}  S2-all={w2[L]-tot}')
print('odd orders through 9 vanish or come from cacti: S1',[str(w1[L]) for L in (5,7,9)],'S2',[str(w2[L]) for L in (5,7,9)])
