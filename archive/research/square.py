"""Exact square-lattice moments at the critical coupling, independent of CSV input.
Python 3.9+. Fixed-up exterior, finite-lattice expansion in the number of down spins.
Each integer pair (a,b) denotes a-b*sqrt(2). During the sweep, polynomial
coefficients of the two nonnegative components occupy disjoint bit fields.
"""
from math import comb
from decimal import Decimal as D, localcontext
from pathlib import Path
from pressure import fejer

def add(x,y):
    return x[0]+y[0], x[1]+y[1]

def mul(x,y):
    return x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0]

def scale(k,x):
    return k*x[0],k*x[1]

def sweep(w, end, m):
    # Every monomial of order k contributes y^j for 0<=j<=2k.
    # Taking the conjugate gives a bound <6^(2k) for each component.
    bits = max(comb(w*end,k)*36**k for k in range(m+1)).bit_length()+1
    mask = (1 << ((m+1)*bits))-1
    digit = (1<<bits)-1
    size = 1<<w
    A,B = [0]*size, [0]*size
    A[0] = 1
    for h in range(1,end+1):
        for i in range(w):
            step = 1<<i
            for start in range(0,size,step*2):
                for u in range(start,start+step):
                    # Clear the old bit for the up spin. The down spin sees
                    # the left and upper neighbors already processed.
                    v = u+step
                    a,b,c,d = A[u],B[u],A[v],B[v]
                    A[u],B[u] = a+c,b+d
                    a,b = 3*a+4*b+c,2*a+3*b+d
                    if i==0 or u & (step>>1)==0:
                        a,b = 3*a+4*b,2*a+3*b
                    A[v],B[v] = (a<<bits)&mask,(b<<bits)&mask
        if h>=w and w+h>=m-2:
            a,b = sum(A),sum(B)
            yield h, [((a >> (j*bits))&digit,(b >> (j*bits))&digit)
                      for j in range(m+1)]

def log_derivative(q,m):
    # t Q' / Q with Q(0)=1.
    f = [(0,0)]
    for j in range(1,m+1):
        v = scale(j,q[j])
        for i in range(1,j):
            v = add(v,scale(-1,mul(q[i],f[j-i])))
        f.append(v)
    return f

def generate(m):
    # For connected support of order <=m, bounding sides sum to at most m+1.
    # A rectangle of sides a,b occurs (w-a+1)_+ (h-b+1)_+ times.
    # Summing by the diagonal w+h and differencing three times gives weight 1.
    g = [(1,0)]+[(0,0)]*m
    for w in range(1,(m+1)//2+1):
        for h,q in sweep(w,m+1-w,m):
            shift = m+1-w-h
            wt = (-1)**(shift+1)*comb(3,shift)*(1 if w==h else 2)
            for j,t in enumerate(log_derivative(q,m)):
                g[j] = add(g[j],scale(wt,t))
    return g

def isotropic_p():
    with localcontext() as ctx:
        ctx.prec = 80
        # Onsager's critical pressure, Catalan constant from Euler acceleration.
        ctx.prec = 80
        pi = 16*sum(D(-1)**i/(D(5)**(2*i+1)*(2*i+1)) for i in range(80))
        pi -= 4*sum(D(-1)**i/(D(239)**(2*i+1)*(2*i+1)) for i in range(30))
        seq = [1/D(2*j+1)**2 for j in range(240)]
        cat = D(0)
        for j in range(240):
            cat += seq[0]/D(2)**(j+1)
            seq = [a-b for a,b in zip(seq,seq[1:])]
        p = D(2).ln()/2+2*cat/pi
        assert abs(p-D("0.929695398341610"))<D("1e-15")
        return p


def benchmark(g):
    with localcontext() as ctx:
        ctx.prec = 160
        root = D(2).sqrt()
        x = [D(a)-root*b for a,b in g]
        assert all(abs(a)<=1 for a in x)
        d = fejer(x)
        p = isotropic_p()
        W = (1+root).ln()+D("0.75")
        out = Path(__file__).resolve().parents[1]/"prl"/"square.dat"
        print("Square lattice. Critical pressure",str(p)[:22])
        with out.open("w") as f:
            print("n X E TminusP ratio",file=f)
            for n in range(2,len(d)):
                W -= d[n]/((n-1)*n*(n+1))
                E = W-p
                X = D(4)*sum((n-j)*d[j] for j in range(1,n))/n**2
                assert X/(32*n*n) <= E <= 8*X/(n*n)
                T = W - d[n]/n * (D(1)/(2*n)+D(1)/(2*(n+1)))
                line = " ".join([str(n)]+[f"{a:.15f}" for a in (X,E,T-p,n*n*E/X)])
                print(line,file=f)
                if n in (4,8,16,len(d)-1):
                    print(line)

if __name__ == "__main__":
    g = generate(31)
    assert g[:9] == generate(8)
    assert g[1] == (-17,-12)
    path = Path(__file__).resolve().parents[1]/"prl"/"square-moments.txt"
    path.write_text("".join(f"{j} {a} {b}\n" for j,(a,b) in enumerate(g)))
    print("Exact critical moments in Z[sqrt(2)]")
    for j,(a,b) in enumerate(g):
        print(j,a,b)
    benchmark(g)
