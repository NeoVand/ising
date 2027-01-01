"""Exact checks of the cut derivative and centered shortest-lift margins."""
from itertools import product
from math import prod

def moments(edges, n):
    # Edge (i,j,a,b) gives exp(2K)=a/b; spin-independent scale cancels.
    W=[]
    for spin in range(1<<n):
        W.append(prod(b if ((spin>>i)^(spin>>j))&1 else a for i,j,a,b in edges))
    for i in range(n):
        for s in range(1<<n):
            if not (s>>i)&1:
                y=s^(1<<i)
                W[s],W[y]=W[s]+W[y],W[s]-W[y]
    return W

def verify():
    # Full cubic cell with distinct weights, including 3 parallel pairs.
    n=8
    edges=[(i,i^b,3+i+b,2) for i in range(n) for b in (1,2,4) if not i&b]
    edges+=[(0,1,1,1),(1,3,11,4),(4,6,7,6)]
    cases=0
    for remove in (False,True):
        w=moments([e for e in edges if not remove or (e[0]^e[1])!=4],n)
        for i,j,*_ in edges:
            edge=(1<<i)|(1<<j)
            for s in range(1<<n):
                if s&edge or s.bit_count()%2:continue
                src=[1<<a for a in range(n) if (s>>a)&1]
                a=w[s|edge]*w[0]-w[s]*w[edge]
                b=sum(w[g|(1<<i)]*w[h|(1<<j)] for g in src for h in src if g!=h)
                assert 0<=a<=b
                cases+=1
    print('cut derivative checks',cases)

def margins():
    cases=0
    for n in range(48,209):
        for R in range(n//16+1):
            for u in range(-(n//2),(n+1)//2):
                l,h=min(0,u)-R,max(0,u)+R
                a=l-(n-2-(h-l+1))//2
                b=a+n-3
                assert l-a>=n//4-R-4 and b-h>=n//4-R-4
                for i in (l,h):
                    for j in (a-1,a,b,b+1):
                        assert min((i-j)%n,(j-i)%n)>=n//4-R-4
                cases+=1
    print('margin checks',cases)
if __name__=='__main__':
    verify()
    margins()
