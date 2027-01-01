"""Integer tests from the high-temperature polynomial of C_n x K_2."""
from math import comb
from functools import lru_cache

def theory(n):
    a = -sum(n*comb(n-d,d)*(-2)**d*(2*n-3*d)//(2*(n-d))
             for d in range(n//2+1))
    return a + 2*(2**n-1)//3

def check(n):
    E = [(j+i,j+(i+1)%n) for j in (0,n) for i in range(n)]+[(i,n+i) for i in range(n)]
    A = (1<<(3*n))-1
    basis = {}
    cycles=[0]
    for i,(v,w) in enumerate(E):
        f=(1<<v)|(1<<w)
        s=1<<i
        while f:
            j=f.bit_length()
            if j not in basis:
                basis[j]=(f,s)
                break
            p,t=basis[j]
            f ^= p
            s ^= t
        if not f:
            cycles += [x^s for x in cycles]
    poly=set(cycles)
    terms=[x for x in cycles if x]
    # Euler derivative of log Z = (Euler derivative Z)/Z.
    # m is support and h subset with exponent two. Return degree times coefficient.
    @lru_cache(None)
    def deriv(m,h):
        res=m.bit_count() if h==0 and m in poly else 0
        for x in terms:
            if (x&m)==x:
                res -= deriv((m^x)|h, h&~x)
        return res
    def match(rem):
        if not rem:
            yield 0
            return
        v=min(rem)
        for i,(x,y) in enumerate(E):
            if v in (x,y) and x in rem and y in rem:
                for m in match(rem-{x,y}): yield m | (1<<i)
    total=0
    count=0
    for m in match(set(range(2*n))):
        val=deriv(A,m)
        r=(m>>(2*n)).bit_count()
        d=(n-r)//2
        aligned=(m&((1<<n)-1))==((m>>n)&((1<<n)-1))
        expected= -(-2)**d*(2*r+d)//2 if aligned else (2**n-1)//3
        assert val==expected*4*n,(n,m,val,expected)
        total+=val
        count+=1
    assert total==theory(n)*4*n
    return len(poly),count,total//(4*n)

if __name__=='__main__':
    for n in (4,6,8):
        print("prism",n,"even subgraphs, perfect matchings, leading coefficient",check(n),flush=True)
    print("formula n=4,6,...,30", [theory(n) for n in range(4,31,2)])
    assert all(theory(n)>0 for n in range(4,14,2))

def cube_test():
    """Check every cube deletion polynomial at t=1/7 in exact arithmetic."""
    from itertools import product
    from decimal import Decimal, localcontext
    states=list(product((-1,1),repeat=2))
    edges=[(e,f) for j in range(4) for e,f in
           [(2*j,(2*j+2)%8),(2*j+1,(2*j+3)%8),(2*j,2*j+1)]]
    cycles=[]
    for x in range(4096):
        d=0
        for i,(a,b) in enumerate(edges):
            if x>>i&1:d^=(1<<a)|(1<<b)
        if not d:cycles.append(x)
    T=[[[ (7+(m&1)*a*c)*(7+((m>>1)&1)*b*d)*(7+((m>>2)&1)*a*b)
        for c,d in states] for a,b in states] for m in range(8)]
    def times(A,B):
        return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
    nums=[1,1]
    for mask in range(4096):
        M=T[mask&7]
        for j in range(1,4):
            M=times(M,T[(mask>>(3*j))&7])
        trace=sum(M[i][i] for i in range(4))
        z=sum(7**(12-x.bit_count()) for x in cycles if x&mask==x)
        assert trace==4**4*z
        nums[mask.bit_count()%2]*=z
    with localcontext() as ctx:
        ctx.prec=55
        print("cube all supports passed, W4(1/7)",(Decimal(nums[0])/Decimal(nums[1])).ln())

if __name__=='__main__': cube_test()
