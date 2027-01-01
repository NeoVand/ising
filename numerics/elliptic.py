# /// script
# dependencies = ["mpmath>=1.3"]
# ///
"""Elliptic separated-pair resolvent versus integer-weight walks in the infinite exterior."""
import mpmath as m
from itertools import product
m.mp.dps=90
steps=[(1,0),(-1,0),(0,1),(0,-1)]
def c(x,y):
    return (1+int(x*y!=0)) if abs(x)+abs(y)==2 else 0
def key(x,y):
    return max(abs(x),abs(y)),min(abs(x),abs(y))
def walks(f,N):
    # Apply 2 A - f diag(c) to the vector c, orbit by orbit.
    v={(2,0):1,(1,1):2}
    a=[]
    for j in range(N+1):
        a.append(4*v.get((2,0),0)+8*v.get((1,1),0))
        v={(x,y):2*sum(v.get(key(x+i,y+k),0) for i,k in steps)-f*c(x,y)*v.get((x,y),0)
           for r in range(2,j+4) for y in range(r//2+1) for x in [r-y]}
    return a
def elliptic(f,s):
    p=m.mpf(16)/s**2
    I=m.ellipk(p)
    J=(I-m.ellipe(p))/p
    L=(2*(1+p)*J-I)/(3*p)
    h=2/(m.pi*s)
    g={(0,0):h*I,(1,1):h*(2*J-I),(2,2):h*(8*L-8*J+I)}
    g[1,0]=(s*g[0,0]-1)/4
    g[2,0]=s*g[1,0]-g[0,0]-2*g[1,1]
    g[2,1]=s*g[1,1]/2-g[1,0]
    g[3,0]=s*g[2,0]-g[1,0]-2*g[2,1]
    g[3,1]=s*g[2,1]-g[1,1]-g[2,0]-g[2,2]
    g[4,0]=s*g[3,0]-g[2,0]-2*g[3,1]
    points=list(product(range(-2,3),repeat=2))
    H=[v for v in points if sum(map(abs,v))<2]
    D=[v for v in points if sum(map(abs,v))==2]
    def G(a,b):
        return m.matrix([[g[key(i-k,j-l)] for k,l in b] for i,j in a])
    R=G(D,D)-G(D,H)*G(H,H)**-1*G(H,D)
    B=m.matrix([[sum(R[D.index(p),j] for j,q in enumerate(D) if c(*q)==d)
                 for d in [1,2]] for p in [(2,0),(1,1)]])
    b=m.matrix([1,2])
    u=m.lu_solve(m.eye(2)+m.mpf(f)/2*B*m.diag(b),B*b)
    return 4*m.fdot(b,u)
if __name__=='__main__':
    N=132
    for f in [0,1,2,3,4]:
        a=walks(f,N)
        for s in (9,11,13):
            approx=m.polyval(a[::-1],m.mpf(1)/(2*s))/s
            exact=elliptic(f,s)
            norm=max(4,2+f)
            bound=m.mpf(20)/(s-norm)*(m.mpf(norm)/s)**(N+1)
            assert abs(exact-approx)<=bound
            print(f,s,m.nstr(exact,21),m.nstr(abs(exact-approx),6),m.nstr(bound,6))
