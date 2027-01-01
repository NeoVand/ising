"""Two-cube check. Factor the transfer across vertical bonds, using integers."""
from math import prod, log
from fractions import Fraction
from decimal import Decimal, localcontext

def free(n,a,b):
    N=n*n
    edges=[(i,i+1) for i in range(N) if (i+1)%n]+[(i,i+n) for i in range(N-n)]
    w=[prod((b+a if ((v>>i)^(v>>j))%2==0 else b-a) for i,j in edges)
       for v in range(1<<N)]
    f=w.copy()
    for _ in range(n-1):
        for i in range(N):
            mask=1<<i
            for v in range(1<<N):
                if (v&mask)==0:
                    g,h=f[v],f[v|mask]
                    f[v]=(b+a)*g+(b-a)*h
                    f[v|mask]=(b-a)*g+(b+a)*h
        f=[x*y for x,y in zip(f,w)]
    return Fraction(sum(f),2**(n**3)*b**(3*N*(n-1)))

def dec(q):
    return (Decimal(q.numerator)/q.denominator).ln()
with localcontext() as ctx:
    ctx.prec=50
    for a,b in [(1,10),(2,9),(1,2),(9,10)]:
        G,H,J=(free(n,a,b) for n in (1,2,4))
        assert G==1 and H>=1
        # exp(32*a2)=J/H^8 and exp(32*a1)=H^4
        assert J>=H**12 and J<=H**8*Fraction(b+a,b)**48
        f1,f2,f4=dec(G),dec(H)/8,dec(J)/64
        c1,c2=2*f2-f1,2*f4-f2
        u=f4+3*dec(Fraction(b+a,b))/4
        print(a,b,'D1, D2, upper using side four',*(format(x,'.14f') for x in [c1,c2,u]))

