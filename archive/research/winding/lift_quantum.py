"""First nonzero Taylor coefficient of the parity pair-product defect.
All edges J=1 and all transverse fields h=1. Exact arithmetic only."""
from fractions import Fraction as Q
from math import factorial


def defect(n,edges,max_degree=24):
    N=1<<n
    diagonal=[sum(1-2*(((s>>a)^(s>>b))&1) for a,b in edges) for s in range(N)]
    M=[[int(i==j) for j in range(N)] for i in range(N)]
    p,r=[],[]
    for k in range(max_degree+1):
        p.append(Q(sum(M[i][i] for i in range(N)),factorial(k)))
        r.append(Q(sum(M[i][N-1-i] for i in range(N)),factorial(k)))
        d=(sum(p[i]*r[k-i] for i in range(k+1))-2**k*r[k])/2
        if d:
            return k,d
        M=[[diagonal[i]*M[i][j]+sum(M[i^(1<<t)][j] for t in range(n))
            for j in range(N)] for i in range(N)]


if __name__=='__main__':
    for name,n,E in [
       ('path',4,[(0,1),(1,2),(2,3)]),
       ('triangle',3,[(0,1),(1,2),(2,0)]),
       ('square',4,[(0,1),(1,2),(2,3),(3,0)]),
       ('claw',4,[(0,1),(0,2),(0,3)]),
       ('2x3 grid',6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)])]:
        result=defect(n,E)
        if name=='path':
            assert result is None
            print(name, 'zero through order 24')
        else:
            k,c=result
            assert c>0
            print(name, 'leading defect =', c, '* beta^',k)
