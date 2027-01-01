"""Joint winding estimates on periodic cubes. Analyze with python -B joint.py.

For direct n=3,4 transfer calculations from scratch run
VECLIB_MAXIMUM_THREADS=3 uv run --with numpy --with scipy python -B joint.py --recheck
"""
from collections import defaultdict
from csv import DictReader
from math import sqrt
from pathlib import Path
from statistics import mean,stdev
import sys


def transfer():
    # 1 - Z(n,n,2n)/Z(n,n,n)^2. Recomputed by --recheck.
    reference = {3:0.08441125938509919,4:0.013942584689671467}
    if '--recheck' in sys.argv:
        from field_spectrum import spectrum,K
        assert K==.221654626
        for n in reference:
            lam=spectrum(n,return_eigenvalues=True,field=.10)
            p=(lam/lam[0])**n
            assert abs(1-(p@p)/sum(p)**2-reference[n]) < 1.e-11
    return reference


def se(z):
    return stdev(z)/sqrt(len(z))


def ratio(x,y):
    # Delta-method influence, paired within each independent chain.
    r=mean(x)/mean(y)
    return r,se([a-r*b for a,b in zip(x,y)])/mean(y)


def read():
    full=defaultdict(dict)
    seeds=set()
    with Path(__file__).with_suffix('.csv').open() as stream:
        for row in DictReader(stream):
            assert float(row['K'])==.221654626 and float(row['h'])==.10
            n,j,half,N=(int(row[k]) for k in ('n','chain','half','steps'))
            assert half in (0,1) and int(row['warm'])==1024
            assert N==16384*{6:8,7:16}.get(n,1)
            assert (j,half) not in full[n]
            ids=tuple(int(row[k]) for k in ('seed_s','seed_t','seed_bonds'))
            s=tuple(int(row[k]) for k in ('x','y','z'))
            z=tuple(int(row[k]) for k in ('xor_xy','xor_xz','xor_yz'))
            u=tuple(int(row[k]) for k in ('both_xy','both_xz','both_yz'))
            union,tri=(int(row[k]) for k in ('any','triple'))
            assert 0<=tri<=min(u) and max(s)<=union<=N
            assert union==sum(s)-sum(u)+tri
            for a,b,c,d in zip((s[0],s[0],s[1]), (s[1],s[2],s[2]), u,z):
                assert c<=min(a,b) and a+b-2*c<=d<=a+b-c
            if half==0:
                assert len(set(ids))==3 and seeds.isdisjoint(ids)
                seeds.update(ids)
            else:
                assert ids==full[n][j,0][0]
            full[n][j,half]=(ids,(sum(s),sum(u),sum(z),union,tri))
    assert sorted(full)==[3,4,5,6,7]
    assert len(seeds)==240
    return full


def main():
    exact=transfer()
    full=read()
    print('Periodic cubes at K=0.221654626, h=0.10 fixed. 16 chains per side, 1024 warm-up sweep pairs each.')
    print('Eight ordered starts (four ++ and four +-), eight random. One new disagreement graph per retained pair.')
    print('q = P(A_i), b = P(A_i and A_j), r = b/q, o = P(A_ij), u = P(any A_i).')
    print('A_ij means some cycle has odd summed seam parity i+j. Axes and unordered pairs averaged within each chain.')
    print('Each estimate is followed by its between-chain SE. Ratio SEs use the paired chain-level delta method.')
    print()
    print(' n   pairs/chain     q          se           b          se           r          se           o          se           u          se')
    stats=[]
    for n,rows in full.items():
        assert len(rows)==32
        N=32768*{6:8,7:16}.get(n,1)
        chains=[]
        split=[]
        for j in range(16):
            left,right=[rows[j,h][1] for h in (0,1)]
            chains.append([(a+b)/denom for a,b,denom in zip(left,right,(3*N,3*N,3*N,N,N))])
            split.append(2*(left[0]-right[0])/(3*N))
        q,b,o,u,tri=zip(*chains)
        rq=ratio(b,q)
        pairs=[(mean(q),se(q)),(mean(b),se(b)),rq,(mean(o),se(o)),(mean(u),se(u))]
        print(f'{n:2d} {N:11d}   '+' '.join(f'{v:.8f}  {e:.8f}' for v,e in pairs))
        p=mean(q)
        zs=mean(split)/se(split)
        init=(mean(q[:8])-mean(q[8:]))/sqrt(se(q[:8])**2+se(q[8:])**2)
        counts=[sum(x[i] for _,x in rows.values()) for i in (1,3,4)]
        stats.append((n,ratio(u,[3*y for y in q]),ratio(o,[2*y for y in q]),*counts,zs,init))
        if n in exact:
            assert abs(p-exact[n])<5*se(q)
    print()
    print(' n    u/(3q)        se     o/(2q)        se    pair hits    union   triple    split z    start z')
    for n,(ru,su),(ro,so),b,u,t,split,init in stats:
        print(f'{n:2d}  {ru:.7f} {su:.7f}  {ro:.7f} {so:.7f}  {b:10d} {u:8d} {t:8d} {split:10.2f} {init:10.2f}')
    print('Pair hits count the three unordered pairs, so each triple contributes three. Union and triple count samples.')
    print('Split z compares the two chain halves for q. Start z compares ordered and random starts for q.')
    print()
    print('Direct transfer q = 1 - Tr(T^(2n))/Tr(T^n)^2, using field_spectrum.py')
    for n,v in exact.items():
        q=[sum(full[n][j,h][1][0] for h in (0,1))/(3*32768) for j in range(16)]
        print(f'n={n}  q_transfer={v:.12f}  (q_MC - q_transfer)/SE={((mean(q)-v)/se(q)):+.3f}')
    print('Errors describe sampling variation only. Small joint counts at large n preclude precise rate fits.')
    print('u/(3q) tests overlap suppression. A separate bulk pressure estimate is needed to compare u to twice the excess.')


if __name__=='__main__':
    main()
