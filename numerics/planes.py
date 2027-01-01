"""Small periodic cylinder. Independent pressure differences check spectral sums.
Standard library only. Decimal calculations are diagnostics, not interval proofs.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
from itertools import permutations, product
import csv
getcontext().prec=72
K=D('0.18')
size=3
masks=range(512)
maps=[]
for a,b in product(permutations(range(3)),repeat=2):
    for flip in (0,1):
        maps.append([3*a[j]+b[i] if flip else 3*a[i]+b[j] for i,j in product(range(3),repeat=2)])
def orbit(x):
    return sorted({sum(((x>>i)&1)<<j for i,j in enumerate(p)) for p in maps})
remaining=set(masks)
orbits=[]
while remaining:
    o=orbit(min(remaining))
    orbits.append(o)
    remaining.difference_update(o)
assert len(orbits)==26 and sum(map(len,orbits))==512
def inside(x):
    return sum(1 for i in range(9) for j in range(i)
               if (i//3==j//3 or i%3==j%3) and x>>i&1 and x>>j&1)
idx=range(len(orbits))
f=(4*K).exp()
layers=[(D(len(o)).sqrt(), o[0].bit_count(),f**inside(o[0])) for o in orbits]
cross=[[sum(f**((o[0]&y).bit_count()) for y in p) for p in orbits] for o in orbits]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mv(A,x):return [dot(row,x) for row in A]
def transfer(h):
    z=(-2*h-12*K).exp()
    a=[(z**s*t).sqrt() for l,s,t in layers]
    B=[[a[i]*a[j]*layers[i][0]/layers[j][0]*cross[i][j] for j in idx] for i in idx]
    v=[D(1)]+[D(0)]*25
    for step in range(2000):
        y=mv(B,v)
        lam=dot(y,y).sqrt()
        u=[x/lam for x in y]
        if max(abs(x-y) for x,y in zip(v,u))<D('1e-61'):break
        v=u
    else:raise ArithmeticError('Perron')
    return 3*K+h+lam.ln()/9,v,[[x/lam for x in row] for row in B]
def test(h):
    p,v,B=transfer(h)
    raw=[D(9-2*s)*x/3 for x,(_,s,_) in zip(v,layers)]
    mean=dot(v,raw)
    spin=[y-mean*x for x,y in zip(v,raw)]
    y=spin
    F=[]
    for i in range(3000):
        F.append(dot(y,spin))
        if i>10 and F[-1]<D('1e-56'):break
        y=mv(B,y)
        off=dot(v,y)
        y=[x-off*r for x,r in zip(y,v)]
    else:raise ArithmeticError('series')
    chi=F[0]+2*sum(F[1:])
    dx=D('1e-15')
    d2=(transfer(h+dx)[0]-2*p+transfer(h-dx)[0])/dx**2
    assert abs(d2-chi)<D('1e-26'), (d2,chi)
    a=[x/F[0] for x in F]
    J=[0]
    rho=(-2*h).exp()
    T0,T1=[D(1)],[D(-1),2/rho]
    for n in range(1,9):
        J.append(a[n]-sum(J[j]*a[n-j] for j in range(1,n)))
        assert J[n]>=0
        r=F[n]/F[n-1]
        trunc=F[0]+2*sum(F[1:n+1])
        geom=trunc+2*F[n]*r/(1-r)
        ret=F[0]*(1+sum(J))/(1-sum(J))
        T=[D(0)]*(n+2)
        for j,c in enumerate(T1):
            T[j]-=2*c
            T[j+1]+=4*c/rho
        for j,c in enumerate(T0):T[j]-=c
        T0,T1=T1,T
        delta=1/sum(T)
        L=[(1-delta*sum(T[:k+1]))/(1+delta) for k in range(n+1)]
        cheb=2*dot(L,F)-F[0]
        assert trunc<=ret+D('1e-52') and ret<=geom+D('1e-52') and max(geom,cheb)<=chi+D('1e-52')
        assert chi-ret <=(chi+F[0])*rho**(n+1)+D('1e-50')
        assert h*(chi-cheb)<=chi/(2*(n+1)**2)
        yield [h,n,chi,chi-trunc,chi-ret,chi-geom,chi-cheb,abs(d2-chi)]
if __name__=='__main__':
    with Path(__file__).with_suffix('.csv').open('w') as fp:
        writer=csv.writer(fp)
        writer.writerow(['h','N','chi','raw','return','geometric','chebyshev','crosscheck'])
        for h in map(D,['.04','.10','.25','.50','1','1.5','2']):
            for row in test(h):writer.writerow([*row[:2]]+[format(v,'.13e') for v in row[2:]])
    print('56 plane tests passed')
