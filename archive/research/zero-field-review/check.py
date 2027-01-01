"""Exact test on periodic two-site layers and rational one-step bound."""
from fractions import Fraction as F
from itertools import product
def count(n,a,b,c,d):
    # Two chains with aligned/opposed weights a,b. Rungs have weights c,d.
    E=[(2*t+s,2*((t+1)%n)+s,int(t==n-1),a,b) for t in range(n) for s in range(2)]
    E+=[(2*t,2*t+1,0,c,d) for t in range(n)]
    mass=[0,0,0]
    for mask in range(1<<len(E)):
        g=[[] for _ in range(2*n)]
        w=1
        for k,(i,j,f,A,B) in enumerate(E):
            if mask>>k & 1:
                w*=A-B
                g[i].append((j,f))
                g[j].append((i,f))
            else: w*=B
        if not w: continue
        # An inconsistent assignment means a cycle of odd seam parity.
        labels={}
        N=0
        for i in range(2*n):
            if i in labels: continue
            stack=[i]
            labels[i]=0
            w*=2
            bad=False
            while stack:
                u=stack.pop()
                for j,f in g[u]:
                    expected=labels[u]^f
                    if j in labels: bad |= labels[j]!=expected
                    else:
                        labels[j]=expected
                        stack.append(j)
            N+=bad
        mass[N]+=w
    states=list(product((0,1),repeat=2))
    T=[[(c if u[0]==u[1] else d)*(a if u[0]==v[0] else b)*(a if u[1]==v[1] else b)
        for v in states] for u in states]
    def mm(X,Y): return [[sum(r*s for r,s in zip(u,v)) for v in zip(*Y)] for u in X]
    H=T
    for _ in range(n-1): H=mm(H,T)
    Z=sum(H[i][i] for i in range(4))
    Zanti=sum(H[i][3-i] for i in range(4))
    Z2=sum(mm(H,H)[i][i] for i in range(4))
    assert Z==sum(mass) and Zanti==mass[0]
    x=F(Z-Zanti,2*Z)
    halfN=F(mass[1]+2*mass[2],2*Z)
    assert 0<x<=F(1,10) and x<=halfN<=x/(1-2*x)
    assert mass[2]>0
    assert 1-2*x<=F(Z2,Z**2)<=1-2*x+2*x*x
    # Collatz-Wielandt bounds on the Perron eigenvalue of T^n.
    v=[1]*4
    for _ in range(32):
        u=[sum(x*y for x,y in zip(row,v)) for row in H]
        ratios=[F(x,y) for x,y in zip(u,v)]
        v=u
    lo,hi=Z/max(ratios)-1,Z/min(ratios)-1
    assert lo>=x/(1-x) and hi<=x+3*x*x
    assert hi-lo<F(1,10**18)
    print(n,a,b,c,d, *(f'{float(t):.10g}' for t in (x,halfN,lo,F(mass[2],Z))))
if __name__=='__main__':
    print('n a b c d x EN/2 U Pr(N=2)')
    for n in (3,4,5):
        for a,b,c,d in [(11,9,1,1),(4,3,5,4),(3,2,7,5),(5,3,3,2)]:
            count(n,a,b,c,d)
    def gain(u): return 1+2*u*u/(1-2*u)
    def cross(x,y): return 2*y*(1-y)*gain(x)
    u=F(103,1000)
    b=cross(u,u)
    c=cross(b,b)
    d=cross(b,u*u/(1-2*u))
    H=cross(c,d)
    assert max(b,c,d)<F(1,2) and H<F(1,10)
    print('H(.103)',H,float(H),'max cover ratio at threshold',1-2*u+2*u*u)
