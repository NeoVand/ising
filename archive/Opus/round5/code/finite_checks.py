"""Finite checks for the field proof (and the audit's replacement of the short-trace input).
(1) r <= p <= (1+r^2)/2 with r=Z^-/Z, p=Z(2n)/Z(n)^2, zero field, small tori sections by transfer matrix.
(2) p=(1+U(2n))/(1+U(n))^2 with a field, and U=(1-p)/2+O((1-p)^2).
(3) ring weight for two currents avoiding the ghost: P(D is a component of odd total flux) = 2 prod M(gamma_i) tau(D)^2,
    full enumeration on a 2-column ladder ring of length 3.   (4) Cov(sigma_A,sigma_B) <= sum Cov(sigma_a,sigma_b), and
    Cov_G(x,y) <= cosh(h)^(-2(dist+1)) on random graphs, showing also that deleting a vertex can RAISE a covariance."""
import numpy as np, itertools, math
def layer(ed,N,K,h):
    s=np.arange(1<<N); x=1-2*((s[:,None]>>np.arange(N))&1); H=K*sum(x[:,a]*x[:,b] for a,b in ed)+h*x.sum(1); d=np.exp(H/2); return d[:,None]*np.exp(K*(x@x.T))*d,(1<<N)-1-s
sq=[(3*i+j,3*((i+1)%3)+j) for i in range(3) for j in range(3)]+[(3*i+j,3*i+(j+1)%3) for i in range(3) for j in range(3)]
for K in (.05,.15,.22,.4):
    T,f=layer(sq,9,K,0.); T/=np.linalg.eigvalsh(T)[-1]; A=T@T@T; Z=np.trace(A); r=np.trace(A[:,f])/Z; p=(A*A.T).sum()/Z**2; print(f'3x3x3 K={K}: r={r:.8f} <= p={p:.8f} <= (1+r^2)/2={(1+r*r)/2:.8f} {r<=p<=(1+r*r)/2}')
for K,h in ((.15,.3),(.3,.2)):
    T,f=layer(sq,9,K,h); e=np.linalg.eigvalsh(T); e/=e[-1]; U=(e[:-1]**3).sum(); U2=(e[:-1]**6).sum(); q=1-(1+U2)/(1+U)**2; print(f'3x3x3 K={K} h={h}: U={U:.6e}, q/2={q/2:.6e}, (U-q/2)/q^2={(U-q/2)/q**2:.3f}')
# (3)
V=6; E=[(0,2),(2,4),(4,0),(1,3),(3,5),(5,1),(0,1),(2,3),(4,5)]; seam={2,5}; K,h=.6,.35
ch,sh=math.cosh(K),math.sinh(K); st=[(0,0,0,1.),(0,0,1,ch*ch-1),(1,0,1,sh*ch),(0,1,1,sh*ch),(1,1,1,sh*sh)]; g=math.cosh(h)
def ZG(ver,ed): 
    ver=list(ver); return sum(math.exp(K*sum(s[ver.index(a)]*s[ver.index(b)] for a,b in ed)+h*sum(s)) for s in itertools.product((1,-1),repeat=len(ver)))/(2*g)**len(ver)
full=ZG(range(V),E); acc={}
def comps(sel,verts):
    p={v:v for v in verts}
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for a,b in sel: p[f(a)]=f(b)
    return p,f
def Mgen(ver,ed,s1):   # sum of two connected currents on ver, first with sources s1, second sourceless
    t=0.
    for c in itertools.product(st,repeat=len(ed)):
        d1={v:0 for v in ver}; d2=dict(d1); w=1.
        for (a,b),x in zip(ed,c): w*=x[3]; d1[a]^=x[0]; d1[b]^=x[0]; d2[a]^=x[1]; d2[b]^=x[1]
        if any(d2.values()) or any(d1[v]!=(v in s1) for v in ver): continue
        p,f=comps([e for e,x in zip(ed,c) if x[2]],ver)
        if len({f(v) for v in ver})==1: t+=w
    return t
def ring(D):
    ed=[e for e in E if e[0] in D and e[1] in D]; t=0.
    for c in itertools.product(st,repeat=len(ed)):
        d1={v:0 for v in D}; d2=dict(d1); w=1.; fl=0
        for e,x in zip(ed,c): w*=x[3]; d1[e[0]]^=x[0]; d1[e[1]]^=x[0]; d2[e[0]]^=x[1]; d2[e[1]]^=x[1]; fl^=(x[0]^x[1]) if E.index(e) in seam else 0
        if not fl or any(d1.values()) or any(d2.values()): continue
        p,f=comps([e for e,x in zip(ed,c) if x[2]],D)
        if len({f(v) for v in D})==1: t+=w
    return t*g**(-2*len(D))
def tau(D): R=[v for v in range(V) if v not in D]; return ZG(R,[e for e in E if e[0] in R and e[1] in R])/full
q=0.
for D in ((0,2,4),(0,1,2,4),(0,1,2,3,4,5),(0,1,2,3,4),(1,3,5)): print('D',D,'ring weight',f'{ring(D)*tau(D)**2:.10f}',end='')or print('')
# D={0,1,2,4}: levels {0,1},{2},{4}; cut points 2 and 4; letters 2->4 and 4->{0,1}->2
m1=Mgen([2,4],[(2,4)],{2,4})*g**-2; m2=Mgen([4,0,1,2],[(4,0),(0,2),(0,1)],{4,2})*g**-6; print(f'product formula for (0,1,2,4): {2*m1*m2*tau((0,1,2,4))**2:.10f};  straight ring: {2*(Mgen([0,2],[(0,2)],{0,2})*g**-2)**3*tau((0,2,4))**2:.10f}')
tot=sum(ring(D)*tau(D)**2 for k in range(3,7) for D in itertools.combinations(range(V),k) if any(set(c)<=set(D) for c in ((0,2,4),(1,3,5),(0,2,3,5,4),(0,1,3,4,2)) ) or k>=5)
x=lambda s:s
def pcover():
    cov=[(a,b+V*(i in seam)) for i,(a,b) in enumerate(E)]+[(a+V,b+V*(1-(i in seam))) for i,(a,b) in enumerate(E)]
    return ZG(range(2*V),cov)/full**2
print(f'1-Z_cov/Z^2 = {1-pcover():.10f}; sum over D of ring weights = {tot:.10f} (exceeds it only by pairs of odd components)')
# (4)
rng=np.random.default_rng(1); worst=[0,0]; up=0
for _ in range(300):
    n=7; ed=[(a,b) for a in range(n) for b in range(a) if rng.random()<.4]; k=rng.uniform(.05,.8); hh=rng.uniform(.05,.8); s=np.array(list(itertools.product((1,-1),repeat=n)))
    def law(ed,keep): 
        w=np.exp(k*sum(s[:,a]*s[:,b] for a,b in ed) +hh*s[:,keep].sum(1)); return w/w.sum()
    w=law(ed,list(range(n))); C=(s*w[:,None]).T@s-np.outer(w@s,w@s); A,B=[0,1,2],[4,5,6]; fA,fB=s[:,A].prod(1),s[:,B].prod(1)
    cv=(w*fA*fB).sum()-(w*fA).sum()*(w*fB).sum(); S=C[np.ix_(A,B)].sum(); worst[0]=max(worst[0],cv/S if S>1e-14 else 0)
    D=np.full((n,n),99); np.fill_diagonal(D,0)
    for a,b in ed: D[a,b]=D[b,a]=1
    for m in range(n): D=np.minimum(D,D[:,m:m+1]+D[m:m+1])
    for a in range(n):
        for b in range(a):
            if D[a,b]<99: worst[1]=max(worst[1],C[a,b]*np.cosh(hh)**(2*(D[a,b]+1)))
    ed2=[e for e in ed if 3 not in e]; w2=law(ed2,[0,1,2,4,5,6]); C2=(s*w2[:,None]).T@s-np.outer(w2@s,w2@s); up+=C2[0,1]>C[0,1]+1e-12
print(f'max Cov(A,B)/sum Cov(a,b) = {worst[0]:.4f} (<=1); max Cov*cosh^(2(d+1)) = {worst[1]:.4f} (<=1); deleting a vertex raised Cov(0,1) in {up} of 300 graphs')
