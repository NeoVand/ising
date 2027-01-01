"""Zero-field cubic Ising (111) layer calculations. Standard library only."""
from math import cosh,sinh,log,log1p,tanh,sqrt,pi,cos,comb
from fractions import Fraction

def triangle(j,n=4096):
    """Return pressure and nearest-neighbor correlation via Houtappel's integral."""
    c,s=cosh(2*j),sinh(2*j)
    total=dtotal=0.
    for i in range(n):
        x=2*pi*(i+.5)/n
        a=c**3+s**3-s*cos(x)
        b=2*s*cos(x/2)
        r=sqrt((a-b)*(a+b))
        da=6*c*s*(c+s)-2*c*cos(x)
        db=4*c*cos(x/2)
        total+=log((a+r)/2)
        dtotal+=(da+(a*da-b*db)/r)/(a+r)
    return log(2)+total/(2*n),dtotal/(6*n)

def first_return(n):
    a=[sum(comb(k,j)**2*comb(2*j,j) for j in range(k+1)) for k in range(n+1)]
    f=[0]
    for k in range(1,n+1):
        f.append(a[k]-sum(f[j]*a[k-j] for j in range(1,k)))
    assert all(h%2==0 for h in f[2:])
    return [0,0]+[h//2 for h in f[2:]]

def layers(k):
    q=cosh(3*k)/cosh(k)
    j=log(q)/4
    g=log(2*cosh(k))+j
    phi1,_=triangle(j)
    phi2,rho=triangle(2*j)
    return j,g,rho,g+phi2-phi1

def positive_tail(k,N=20):
    if k==0: return 0.
    c=cosh(k)+sinh(k)*tanh(5*k)
    v=tanh(k)
    return sum(h*k**2*v**(2*n-2)*c**(-2*(8*n+2)) for n,h in enumerate(first_return(N)) if n>=3)

def fourth_layer(k):
    if k==0: return log(2)
    j,g,rho,_=layers(k)
    c=(tanh(3*k)+tanh(k))/4
    d=(3*tanh(k)-tanh(3*k))/4
    q4=min(1,3*rho*rho if 6*tanh(2*j)<1 else 1)
    r=max(tanh(k)**2,c*c*(1+5*rho+3*rho*rho)-c*d*(2*rho+4*q4)+d*d*rho*rho)
    p=r*tanh(j)/(1+r*tanh(j))
    def triangle_gain(z,o): return 3*o**2*z*(1/r-1)+o**3*(1/r**3-1)
    a=triangle_gain(1-p,p)
    b=triangle_gain((1-p)*(1-p*p)/(1+a),p*(1-p)**2/(1+a))
    return g+3*log(cosh(j))+3*log1p(r*tanh(j))+log1p(a)+log1p(b/(1+b)**3)

def series_check():
    # Exact formal series in X = tanh(K)^2. Coefficients of p - log(2) - 3 log cosh(K).
    from collections import defaultdict
    N=5
    def mul(a,b): return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N+1)]
    def add(a,b): return [x+y for x,y in zip(a,b)]
    def scale(a,b): return [x*b for x in a]
    def sub(a,b): return add(a,scale(b,-1))
    e=[1]+[0]*N
    def inv(a):
        b=[Fraction(1,a[0])]
        for i in range(1,N+1): b.append(-sum(a[j]*b[i-j] for j in range(1,i+1))/a[0])
        return b
    def lognorm(a):
        z=sub(e,scale(a,Fraction(1,a[0])))
        out=[0]*(N+1)
        prod=e
        for i in range(1,N+1):
            prod=mul(prod,z)
            out=sub(out,scale(prod,Fraction(1,i)))
        return out
    def lattice(q):
        a=add(mul(q,q),scale(e,3))
        t=mul(sub(q,e),inv(a))
        out=lognorm(a)
        prod=e
        paths={(0,0):1}
        for i in range(1,N+1):
            nex=defaultdict(int)
            for (x,y),w in paths.items():
                for dx,dy in ((1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)):
                    nex[x+dx,y+dy]+=w
            paths=nex
            prod=mul(prod,t)
            out=sub(out,scale(prod,Fraction(paths[0,0],i)))
        return scale(out,Fraction(1,2))
    om=[1,-1]+[0]*(N-1)
    q=mul([1,3]+[0]*(N-1),inv(om))
    out=add(lognorm(om),sub(lattice(mul(q,q)),lattice(q)))
    assert out[:4]==[0,0,3,7]
    return out

if __name__=="__main__":
    print("D2 series above independent edges, coefficients of tanh(K)^(2j):", *series_check())
    print("Directed polygons, semiperimeter 2..10:", *first_return(10)[2:])
    print("K           D2             isolated correction (n<=20)    D3 lower")
    for k in [.01,.05,.1,.15,.2,.221654626,.25,.3,.4,.6,1]:
        print(f"{k:.9f} {layers(k)[3]:.12f} {positive_tail(k):.9e}           {fourth_layer(k):.12f}")
