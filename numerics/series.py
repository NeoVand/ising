"""Exact high-field plane expansion on Z^3. Python standard library only.
A rooted deletion recursion. Integer input f=exp(4K)-1. No input series.
"""
from functools import lru_cache
from fractions import Fraction as Q
import argparse
origin=(0,0,0)
directions=((0,0,1),(0,0,-1),(0,1,0),(0,-1,0),(1,0,0),(-1,0,0))
def mul(a,b,d):
    p=[0]*(d+1)
    for i,x in enumerate(a[:d+1]):
        if x:
            for j,y in enumerate(b[:d+1-i]):
                p[i+j]+=x*y
    return p
def div(a,b,d):
    p=[0]*(d+1)
    for i in range(d+1):
        p[i]=(a[i] if i<len(a) else 0)-sum(p[i-j]*b[j] for j in range(1,min(i+1,len(b))))
        assert b[0] and p[i]%b[0]==0
        p[i]//=b[0]
    return p
def plane(d,f,dirs=directions):
    # A negative map entry means deleted. Positive entries count prior activity boosts.
    # Every derivative is a logarithmic derivative summed over a layer.
    @lru_cache(None)
    def visit(k,state):
        cfg=dict(state)
        base=(1+f)**cfg.get(origin,0)
        if k==1:return [0,base],{0:[0,base]}
        p=[0,base]+[0]*(k-1)
        dp={0:p[:]}
        cfg[origin]=-1
        for x in dirs:
            if cfg.get(x)==-1:continue
            new=[]
            for (a,b,c),val in cfg.items():
                u,v,w=a-x[0],b-x[1],c-x[2]
                if abs(u)+abs(v)+abs(w)<k-1:new.append(((u,v,w),val))
            child,dc=visit(k-1,tuple(sorted(new)))
            cfg[x]=cfg.get(x,0)+1
            y=[1]+[f*v for v in child[1:]]
            dp={r:mul(row,y,k) for r,row in dp.items()}
            for r,row in dc.items():
                a=dp.setdefault(r+x[2],[0]*(k+1))
                for j,v in enumerate(mul(p,row,k)):
                    a[j]+=f*v
            p=mul(p,y,k)
        den=p[:];den[0]=1
        square=mul(den,den,k)
        return div(p,den,k),{r:div(row,square,k) for r,row in dp.items()}
    occ,rows=visit(d,())
    assert all(rows[r]==rows[-r] for r in rows)
    for j in range(d+1):assert sum(row[j] for row in rows.values())==j*occ[j]
    visit.cache_clear()
    return occ,rows
def run(N=3,f=1,dirs=directions):
    assert f>0 and N>=1
    d=2*N+2
    occ,R=plane(d,f,dirs)
    a=[[1]+[0]*N]
    J=[None]
    for t in range(1,N+2):
        assert not any(R[t][:t+1]) and R[t][t+1]==f**t
        a.append(div(R[t][t+1:], [f**t*x for x in R[0][1:]],N))
        j=a[t][:]
        for l in range(1,t):
            j=[x-y for x,y in zip(j,mul(J[l],a[t-l],N))]
        if t>=2:
            assert not any(j[:t+1])
            if t+1<=N:assert j[t+1]==8*f**(t+2)*(1+f)**(t-1)
        J.append(j)
    def kernel(w):
        value=[0]*(N+1)
        power=[1]
        for t in range(1,N+2):
            power=mul(power,w,N)
            value=[x+y for x,y in zip(value,mul(power,J[t],N))]
        return value
    w=[1]+[0]*N
    for i in range(1,N+1):
        w[i]=-kernel(w)[i]
    assert kernel(w)==[1]+[0]*N
    # log(w) via logarithmic derivative
    der=div([(j+1)*x for j,x in enumerate(w[1:])],w,N-1)
    correction=[Q(x,j+1) for j,x in enumerate(der)]
    assert correction[0]==2-8*f
    if f==1:assert correction[:4]==[-6,-25,-72,Q(-857,2)][:N]
    return occ,correction,J
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--order',type=int,default=3)
    args.add_argument('--f',type=int,default=1)
    args.add_argument('--reverse',action='store_true')
    a=args.parse_args()
    occ,m,J=run(a.order,a.f,directions[::-1] if a.reverse else directions)
    print('f',a.f,'axial mass after adding log(z f)',*[str(x) for x in m])
    print('pressure after subtracting 3K+h',*[str(Q(x,i)) for i,x in enumerate(occ) if i])
    for t in range(1,len(J)):print('scaled return',t,*J[t])
