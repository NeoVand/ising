"""Enumerate labelled quartic multigraphs with loops and compare rooted
cactus recursion independently. All weights are rational. No graph package.
"""
from math import factorial
from fractions import Fraction as F
from collections import Counter

def graphs(n):
    m=[[0]*n for _ in range(n)]
    left=[4]*n
    def row(i):
        if i==n:
            yield m
            return
        def fill(j):
            if j==n:
                if left[i]==0: yield from row(i+1)
                return
            for e in range(min(left[i]//(2 if j==i else 1),left[j])+1):
                m[i][j]=m[j][i]=e
                left[i]-=e
                left[j]-=e
                yield from fill(j+1)
                left[j]+=e
                left[i]+=e
            m[i][j]=m[j][i]=0
        yield from fill(i)
    return row(0)

def cactus(m):
    # After deleting any edge of a connected cactus there is precisely
    # one simple path between the two endpoints. Loops qualify automatically.
    n=len(m)
    seen={0}
    for i in range(n):
        seen.update([j for k in seen for j,t in enumerate(m[k]) if t])
    if len(seen)<n: return False
    def paths(i,j,used):
        if i==j:return 1
        used|=1<<i
        ans=0
        for k,c in enumerate(m[i]):
            if c and not used>>k&1:
                ans+=c*paths(k,j,used)
                if ans>1:break
        return ans
    for i in range(n):
        for j in range(i):
            if not m[i][j]: continue
            m[i][j]-=1; m[j][i]-=1
            a=paths(i,j,0)
            m[i][j]+=1; m[j][i]+=1
            if a!=1:return False
    return True

def enumerate_coeff(n):
    # Exact coefficients as a polynomial in diagonal/off-diagonal H on
    # the two-point translation group. Fix site zero for the first vertex.
    weights=Counter()
    count=0
    for m in graphs(n):
        if not cactus(m):continue
        count+=1
        aut=1
        pairs=[]
        for i in range(n):
            aut*=2**m[i][i]*factorial(m[i][i])
            for j in range(i):
                v=m[i][j]
                if v:
                    aut*=factorial(v)
                    pairs.append((i,j,v))
        for z in range(0,1<<n,2):
            diff=sum(v for i,j,v in pairs if ((z>>i)^(z>>j))&1)
            weights[diff]+=F((-2)**n,aut*factorial(n))
    return count,weights

def rooted(N,p,q):
    # h = sum_j (-u h)^j B_{j+1}, B_l = (H^l)_{00}.
    h=[p]
    power=lambda k: ((p+q)**k+(p-q)**k)//2
    def coeff(k,j):
        if j==0:return int(k==0)
        return sum(h[a]*coeff(k-a,j-1) for a in range(k+1))
    for r in range(1,N):
        h.append(sum((-1)**j*power(j+1)*coeff(r-j,j) for j in range(1,r+1)))
    return F(-coeff(N-1,2),4*N)

if __name__=='__main__':
    for n in range(1,7):
        count,w=enumerate_coeff(n)
        # Homogeneous degree 2n, hence 2n+1 evaluations suffice.
        for q in range(2*n+1):
            assert sum(v*q**k for k,v in w.items())==rooted(n,1,q)
        print(n,'labelled cacti',count,'weights at p=1 from q^0 to q^'+str(2*n),
              *[w[k] for k in range(2*n+1)],flush=True)
    print('PASS all two-site kernels through order 6')

