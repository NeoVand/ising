"""Exact integer checks; run python3 check.py. Standard library only."""
from itertools import combinations
from math import comb
from fractions import Fraction

def hpoly(V,E):
    d={0:[1]}
    for i,j in E:
        q=2**i+2**j
        r={a:list(p)+[0] for a,p in d.items()}
        for a,p in d.items():
            x=r.setdefault(q^a,[0]*(len(p)+1))
            for j,t in enumerate(p): x[j+1]+=t
        d=r
    return {a:[(j,t) for j,t in enumerate(p) if t] for a,p in d.items()}

def logs(V,E,N,M):
    """Padded arrays [degree d] d·log Z; all spin-even configurations included."""
    P=hpoly(V,E)
    state={0:[1]+[0]*M}
    logs=[[0]*(M+1)]
    for n in range(1,N+1):
        r={}
        for a,p in state.items():
            for c,q in P.items():
                b=a^c
                dst=r.setdefault(b,[0]*(M+1))
                for i,t in q:
                    w=i+b.bit_count()
                    for j in range(M+1-w):
                        dst[w+j]+=t*p[j]
        state=r
        T=r[0]
        F=[0]
        for j in range(1,M+1):
            F.append(j*T[j]-sum(F[k]*T[j-k] for k in range(1,j)))
        logs.append(F)
    return logs

def pair(V,E,hmax):
    """Independent hard-core pair walk counts."""
    origin={2**i+2**j for i,j in E}
    values={q:1 for q in origin}
    ans=[]
    for _ in range(hmax+1):
        ans.append(sum(values.get(q,0) for q in origin))
        row={}
        for u,a in values.items():
            for v in origin:
                if (u&v).bit_count()==1: row[u^v]=row.get(u^v,0)+a
        values=row
    return ans

def check(V,E,nmax,H):
    L=logs(V,E,nmax,2*nmax+H)
    A=pair(V,E,H)
    for n in range(2,nmax+1):
        assert all(L[n][i]-2*L[n-1][i]+L[n-2][i]==0 for i in range(2*n))
    for h in range(H+1):
        C=[]
        for n in range(2,nmax+1):
            d=2*n+h
            C.append(Fraction(L[n][d]-2*L[n-1][d]+L[n-2][d],d))
        for _ in range(h): C=[z-y for y,z in zip(C,C[1:])]
        # A heavy run can use at most h/2 vertical steps.
        C=C[h//2:]
        assert C and set(C)=={A[h]}, (h,C,A[h])
    print(V,'sites per layer through',nmax,'layers; exact moments',A)

def square(N):
    T=[(1,0),(0,1),(-1,0),(0,-1)]
    v={e:1 for e in T}
    a=[]
    for h in range(N+1):
        a.append(sum(v.get(e,0) for e in T)//2)
        z={}
        for (x,y),m in v.items():
            for i,j in T:
                q=(x+i,y+j)
                if q!=(0,0): z[q]=z.get(q,0)+2*m
        v=z
    g=[0 if j%2 else comb(j,j//2)**2 * 2**j for j in range(N+3)]
    for n in range(2,N+3):
        assert g[n]==8*sum(a[j]*g[n-2-j] for j in range(n-1))
    print('square first-return test through',N,'moments')
    print('even moments 0..16',a[:17:2])
    print('exact isotropic leading-sector polynomial terms')
    for j in range(4,35,2):
        # t^4/(1-t²) times M(t³/(1-t²)).
        c=sum(a[h]*comb((j-4-3*h)//2+h,h) for h in range(0,(j-4)//3+1,2))
        print(j,c)

if __name__=='__main__':
    check(6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)],22,12)
    check(4,list(combinations(range(4),2)),29,16)
    square(60)
