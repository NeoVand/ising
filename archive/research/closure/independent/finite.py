# /// script
# dependencies = ["mpmath>=1.3"]
# ///
"""A finite stress test, not an estimate of the bulk pressure.
Direct sign averages on the side-two periodic cube, with parallel bonds.
Exact arithmetic through link degree eight. Then high-precision comparison
of raw and transformed partial sums at the physical endpoint.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb,factorial
import mpmath as mp

def parity(t): return t.bit_count()
n=8
x=F(159,1000)
levels=[6-4*j for j in range(4)]
b=sum(F(comb(3,j))/(1-x*a) for j,a in enumerate(levels))/n
A=[1/(b*(1-x*a))-1 for a in levels]
rho=A[0]
g=[sum((-1)**parity(z&k)*A[parity(k)] for k in range(n))/n for z in range(n)]
assert g[0]==0 and sum(g)==rho

patterns=Counter()
for spins in product((-1,1),repeat=n):
    s=[0]*4
    for k in range(n):
        s[parity(k)]+=sum((-1)**parity(z&k)*v for z,v in enumerate(spins))**2
    patterns[tuple(s)]+=1

def direct(A,M,zero,one):
    """Log sign series + determinant for v -> lambda=v/(1+rho*(1-v))."""
    p=A[0]/(one+A[0])
    r=[(A[0]-a)/(one+A[0]) for a in A]
    u=[[zero]+[(A[j]/(one+A[0]))*r[j]**(m-1) for m in range(1,M+1)] for j in range(4)]
    total=[zero]*(M+1)
    for s,count in patterns.items():
        y=[sum(s[j]*u[j][m] for j in range(4))*m/(2*n) for m in range(M+1)]
        f=[one]
        for m in range(1,M+1):
            f.append(sum(y[j]*f[m-j] for j in range(1,m+1))/m)
            total[m]+=count*f[m]/(2**n)
    L=[zero]
    for m in range(1,M+1):
        L.append(total[m]-sum((j*L[j]*total[m-j] for j in range(1,m)),zero)/m)
    return [zero]+[(L[m]+sum(comb(3,j)*(r[j]**m-p**m) for j in range(4))/(2*m))/n for m in range(1,M+1)]

def return_to_link(v,rho):
    return [v[0]]+[(1+rho)**m*sum(v[j]*comb(m-1,j-1)*(-rho/(1+rho))**(m-j) for j in range(1,m+1)) for m in range(1,len(v))]

def diagrams():
    """Independent Wick sums in real space including coincident assignments."""
    D=[F(0)]*9
    D[4]=sum(y**4 for y in g)/12
    D[6]=F(8,45)*sum(y**6 for y in g)
    D[8]=F(272**2,2*factorial(8))*sum(y**8 for y in g)
    for i,j in product(range(n),repeat=2):
        a,c,d=g[i],g[j],g[i^j]
        D[6]-=a*a*c*c*d*d/6
        D[7]+=F(8,9)*a**3*c**3*d
        D[8]-=F(4*272,2*24**2)*a**4*c**4
        D[8]-=F(8,3)*a**2*c**2*d**4
        for k in range(n):
            D[8]+=a**3*g[j^k]**3*c*g[i^k]/9
            D[8]+=(a*d*g[j^k]*g[k])**2/8
            D[8]+=a**2*g[j^k]**2*c*g[k]*d*g[i^k]/2
    return D

def log_map(v,M):
    # [z^j](-log(1-z))^m = m!/j! times unsigned Stirling numbers.
    L=mp.log(mp.log(M)); u=1-mp.exp(-L)
    weights=[mp.mpf(1)]
    ret=mp.mpf(0)
    for j in range(1,M+1):
        weights=[0]+[((j-1)*(weights[m] if m<j else 0)+m*weights[m-1]/L)/j for m in range(1,j+1)]
        ret+=u**j*sum(v[k]*weights[k] for k in range(1,j+1))
    return ret

if __name__=='__main__':
    direct8=return_to_link(direct(A,8,F(0),F(1)),rho)
    D=diagrams()
    for i,(a,c) in enumerate(zip(D,direct8)):
        assert a==c,(i,float(a),float(c))
    print('Exact agreement with the Wick sums through link degree 8.')
    print('Side two torus only, x=0.159. Distinct Fourier power patterns:',len(patterns))
    mp.mp.dps=250
    a=[mp.mpf(u.numerator)/u.denominator for u in A]
    exact=mp.log(sum(c*mp.exp(sum(s[j]*a[j]/(1+a[j]) for j in range(4))/(2*n)) for s,c in patterns.items())/(2**n))/n
    exact-=sum(comb(3,j)*mp.log(1+a[j]) for j in range(4))/(2*n)
    print('Reference correction per site',mp.nstr(exact,20))
    v=direct(a,160,mp.mpf(0),mp.mpf(1))
    raw=return_to_link(v,a[0])
    print('order    absolute errors: raw links       Mobius only        Mobius + log')
    for M in (8,16,32,64,96,128,160):
        print('%4d'%M,*[mp.nstr(abs(s-exact),8).rjust(19) for s in (sum(raw[:M+1]),sum(v[:M+1]),log_map(v,M))],flush=True)
