"""Calculate three-seam and cube pressures from exact integer spin counts.
Replay with python3 unified/fcc.py. No third-party Python package is needed.
P34 uses the same evaluated moments and normalization as bulk.py.
"""
from collections import defaultdict
from csv import DictReader
from decimal import Decimal as D, localcontext
from math import comb
from pathlib import Path

here=Path(__file__).resolve().parent
K=D('0.221654626')


def read():
    hist=defaultdict(dict)
    with (here/'fcc_hist.csv').open() as handle:
        for row in DictReader(handle):
            n,k,b,c=(int(row[key]) for key in ('n','down','boundary','count'))
            counts=hist[row['shape'],n]
            assert (k,b) not in counts and c>0
            counts[k,b]=c
    assert set(hist)=={(shape,n) for shape in ('cube','fcc') for n in (2,3)}
    for (shape,n),counts in hist.items():
        V=(2 if shape=='fcc' else 1)*n**3
        totals=[0]*(V+1)
        for (k,b),c in counts.items():
            assert 0<=k<=V and 0<=b<=min(6*k,6*(V-k),3*V) and b%2==0
            assert counts[V-k,b]==c
            totals[k]+=c
        assert totals==[comb(V,k) for k in range(V+1)]
        assert sum(b*c for (k,b),c in counts.items())==3*V*(1<<(V-1))
        assert counts[0,0]==1 and counts[1,6]==V
    return hist


def evaluate(prec):
    hist=read()
    G={int(i):D(t) for i,t in (line.split() for line in (here/'G34.txt').read_text().splitlines())}
    assert list(G)==list(range(1,35))
    transfer={int(line.split()[0]):list(map(D,line.split()[1:])) for line in (here/'transfer.txt').read_text().splitlines()}
    ref={}
    for line in (here/'bulk.txt').read_text().splitlines()[2:]:
        h,n,p,tail,cube,long,hat,*_=line.split()
        ref[D(h),int(n)]=(D(p),D(cube),D(hat))
    out=[]
    with localcontext() as ctx:
        ctx.prec=prec
        w=(-2*K).exp()
        a=w**6
        u=(4*K).exp()-1
        coeffs={}
        for pair,H in hist.items():
            shape,n=pair
            V=(2 if shape=='fcc' else 1)*n**3
            z=[D(0)]*(V+1)
            for (k,b),cnt in H.items():
                z[k]+=cnt*w**b
            coeffs[pair]=z
            # Recurrence for the coefficients of log(sum z[k] q^k)/V.
            s=2*n if shape=='fcc' else n
            excess=(6+12*comb(2*n,n))*(a*u)**s/(2*s) if shape=='fcc' else 3*(a*u)**s/s
            logz={}
            for j in range(1,s+1):
                logz[j]=(j*z[j]-sum(i*logz[i]*z[j-i] for i in range(1,j)))/j
                diff=logz[j]/V+G[j]/j
                assert abs(diff-(excess if j==s else 0))<D('1e-42')
            if shape=='fcc':
                out.append(f'n={n}   verified matching through q^{s-1}, [q^{s}](p_FCC-P) = {excess:.14E}')
        out.append('h    n    p_FCC               p_FCC-P34     leading term    p_cube-P34       P_hat-P34        q_xyz')
        for h in map(D,['0.10','0.25','0.50','1.00']):
            q=(-2*h).exp()
            p=3*K+h-sum(G[i]*q**i/i for i in G)
            for n in [2,3]:
                def pressure(shape):
                    z=coeffs[shape,n]
                    return 3*K+h+sum(c*q**k for k,c in enumerate(z)).ln()/(len(z)-1)
                cube=pressure('cube')
                fcc=pressure('fcc')
                lead=(6+12*comb(2*n,n))*(q*a*u)**(2*n)/(4*n)
                qxyz=1-(2*n**3*(fcc-cube)).exp()
                assert 0<qxyz<1
                if h==D('0.10'):
                    _,qi,pc=transfer[n]
                    assert abs(cube-pc)<D('1e-14')
                    assert abs(qxyz-(1-(2*n**3*(fcc-pc)).exp()))<D('1e-12')
                    assert qi<=qxyz<=1-(1-qi)**3
                    hat=cube+3*(1-qi).ln()/(2*n**3)-p
                else:
                    ps,c,hat=ref[h,n]
                    assert abs(p-ps)<D('1e-14')
                    assert abs(cube-p-c)<D('1e-10')
                out.append(f'{h} {n:2d}  {fcc:.16f}  {fcc-p:+.7E}  {lead:.7E}  {cube-p:+.7E}  {hat:+.7E}  {qxyz:.13f}')
            out.append(f'P34={p:.16f}   absolute truncation bound={q**35/(35*(1-q)):.6E}')
    return out


if __name__=='__main__':
    lines=evaluate(65)
    assert lines==evaluate(95)
    print('K=0.221654626. Exact cut histograms, decimal evaluations agree at 65 and 95 digits of working precision.')
    print(*lines,sep='\n')
    print('P34 is the 34-term reference; its truncation bound assumes the supplied moments and excludes roundoff.')
    print('P_hat differences use bulk.txt, or transfer.txt at h=0.10. q_xyz = 1−Z_FCC/Z_cube².')
