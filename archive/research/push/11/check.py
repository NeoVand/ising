"""Exact projected prism sums. Standard library, Python 3.10+."""
from math import comb
from fractions import Fraction as F
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product

def C(a,b):
    if b<0:return 0
    if a>=0:return comb(a,b)
    return (-1)**b*comb(b-1-a,b)

def series(k,N):
    """Row m contains coefficients t^(8m+2j), 0<=j<=k, for prism of size n=2m."""
    rows=[[F(0)]*(k+1) for _ in range(N+1)]
    for w in range(4+k//2):
        W=(1<<w)-1
        for s in range((4+2*k-w)//2+1):
            if w+s==0:continue
            @lru_cache(None)
            def edges(A,U,b):
                res=[]
                for H,V in product(range(1<<w),range(1<<s)):
                    if V==0 and H in [0,W]: lower=1
                    else: lower=0
                    L=w+(A^H).bit_count()+2*((U|V).bit_count()+b)-4
                    for h in range((2*k-L)//2+1):
                        e=L+2*h
                        if e<0:continue
                        for l in range(b+1):
                            if h+l<lower:continue
                            if H==A and U==V and l==b and h==0:continue
                            res.append(((H,V,h+l),e,C(b,l)*C(-w-s-b,h)))
                return res
            for a in range(w+1):
                if s==0 and a in [0,w]:continue
                root=((1<<a)-1,(1<<s)-1,0)
                mult=F((-1)**(w+s-1)*comb(w+s,w)*comb(w,a),w+s)
                prev={(root,0):1}
                for n in range(1,2*N+1):
                    new=defaultdict(int)
                    for (state,d),z in prev.items():
                        for nxt,e,r in edges(*state):
                            if d+e<=2*k:new[nxt,d+e]+=z*r
                    prev=new
                    if n%2==0:
                        for j in range(k+1):
                            rows[n//2][j]+=mult*prev.get((root,2*j),0)
    return rows

def brute(n,k):
    """Möbius projection over every deletion mask; no color transfer."""
    E=[(i+u,(i+1)%n+u) for u in (0,n) for i in range(n)]+[(i,n+i) for i in range(n)]
    # Elementary plaquettes and upper rail generate the cycle space.
    basis=[(1<<n)-1]+[(1<<i)|(1<<(n+i))|(1<<(2*n+i))|(1<<(2*n+(i+1)%n)) for i in range(n)]
    ev=[0]
    for h in basis:ev+= [x^h for x in ev]
    assert len(set(ev))==2**(n+1)
    for x in ev:
        z=0
        for j,(a,b) in enumerate(E):
            if x>>j&1:z^=1<<a|1<<b
        assert z==0
    M=2*n+k
    tot=[0]*(M+1)
    # Separate even edge-count polynomials by storing counts as bytes.
    z=[0]*(1<<(3*n))
    for x in ev:z[x]=1<<(8*(x.bit_count()//2))
    assert len(ev)<256
    for i in range(3*n):
        d=1<<i
        for j in range(len(z)):
            if j&d:z[j]+=z[j-d]
    counts=Counter()
    for j,v in enumerate(z):counts[v]+=(-1)**j.bit_count()
    for v,mul in counts.items():
        if not mul:continue
        p=[(v>>(8*i))&255 for i in range(M+1)]
        log=[0]
        for i in range(1,M+1):
            val=i*p[i]-sum(log[l]*p[i-l] for l in range(1,i))
            log.append(val);tot[i]+=mul*val
    assert not any(tot[:2*n])
    return [F(tot[i],i) for i in range(2*n,M+1)]

def leading(n):
    return F(2*(2**n-1),3)-sum(F(n*comb(n-j,j)*(-2)**j*(2*n-3*j),2*(n-j)) for j in range(n//2+1))
def mult(x,y):
    out=[0]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):out[i+j]+=a*b
    return out

if __name__=='__main__':
    K,N=4,56
    rows=series(K,N)
    for n in (4,6):
        direct=brute(n,K)
        assert rows[n//2]==direct,(n,direct,rows[n//2])
        print('deletion masks',1<<(3*n),'n',n,'coefficients',*direct)
    for m in range(2,N+1):
        assert rows[m][0]==leading(2*m)
    for m in range(2,9):print('n',2*m,*rows[m])
    Q=mult(mult([1,-1],[1,-4]),[1,3,4])
    for k in range(1,K+1):
        f=[r[k] if i>=2 else 0 for i,r in enumerate(rows)]
        for j in range(1,2*k+2):
            f=mult(f,Q)[:N+1]
        while f[-1]==0:f.pop()
        assert len(f)-1<=9*k+4
        h=F(1,4)
        ratio=sum(a*h**i for i,a in enumerate(f))/((1-h)*(1+3*h+4*h*h))**j
        assert ratio==F(2*4**k,3)
        print('defect',k,'pole coefficient',ratio,'numerator over Q^'+str(j),*f)
