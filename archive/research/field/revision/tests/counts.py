"""Directed bounds on centered-sector effective counts from integer.csv alone.

No leading-mode solver, coefficient series or floating-point arithmetic is used.
"""
import csv
from fractions import Fraction as Q
from bounds import HERE, S, I, num, data, exact_interval


def fixed(k, places=15):
    """Format an integer multiple of 10**(-places) without conversion to float."""
    assert k >= 0
    a,b=divmod(k,10**places)
    return f'{a}.{b:0{places}d}'


def lower(x):
    return fixed(x.l*10**15//S)


def upper(x):
    return fixed(-(-x.u*10**15//S))


def root_upper(x,n):
    """Smallest multiple of 1e-15 with nth power at least x.u/S."""
    lo,hi=0,10**15
    assert 0 < x.u <= S
    target=x.u*hi**n
    while hi-lo>1:
        k=(lo+hi)//2
        if S*k**n >= target:
            hi=k
        else:
            lo=k
    assert S*lo**n < target <= S*hi**n
    return fixed(hi)


def counts(rows):
    n=int(rows[0]['n'])
    assert n in (3,4)
    points={(a,b) for a in range(n) for b in range(n)}
    assert len(rows)==n*n and {(int(r['x']),int(r['y'])) for r in rows}==points
    cos=[1,Q(-1,2),Q(-1,2)] if n==3 else [1,0,-1,0]
    sector={}
    for d in (1,2,4):
        Z={(int(r['x']),int(r['y'])):exact_interval(r,d) for r in rows}
        for a,b in points:
            sector[d,a,b]=sum(z*cos[(a*x+b*y)%n] for (x,y),z in Z.items())/(n*n)
            # Exact cancellation of the imaginary part by reflection.
            assert all((z-Z[-x%n,-y%n]).l <= 0 <= (z-Z[-x%n,-y%n]).u
                       for (x,y),z in Z.items())
    # Every trace is already scaled by a fixed positive scalar per step.
    # x denotes the nth power of the scaled Perron root.
    A,B=sector[2,0,0],sector[4,0,0]
    ell=(B/A).sqrt()
    u=B.sqrt().sqrt()
    disc0=2*B-A**2
    assert disc0.l > 0
    closed=((A+disc0.sqrt())/2).sqrt()
    x=I(max(ell.l,closed.l),u.u)
    assert 0 < x.l <= x.u

    out={}
    for a,b in sorted(points):
        # The factors x^(-1) and x^(-2) cancel. Only (0,0) needs
        # subtraction of the Perron state.
        s=sector[1,a,b]
        t=sector[2,a,b]
        if (a,b)==(0,0):
            s=s-x
            t=t-x**2
        assert s.l>0 and t.l>0
        count=s**2/t
        # Check a second evaluation through the normalized moments.
        delta=int((a,b)==(0,0))
        normalized=(sector[1,a,b]/x-delta)**2/(sector[2,a,b]/x**2-delta)
        assert max(normalized.l,count.l)<=min(normalized.u,count.u)
        assert S < count.l <= count.u < 2*S
        # Write p_i for the normalized nth powers, p_1 the largest.
        # p_1 >= 1/count > 1/2 and 1/count <= p_1^2+(1-p_1)^2.
        share=(1+(2/count-1).sqrt())/2
        assert 2*share.l>S
        rpow=(1-share)/share
        out[a,b]=(lower(count),upper(count),upper(rpow),root_upper(rpow,n),lower(share))
    for a,b in points:
        # Signed coordinate permutations are exact symmetries.
        for i,j in ((-a,b),(a,-b),(b,a)):
            assert out[a,b]==out[i%n,j%n]
    return out


def run():
    all_data=data('integer.csv')
    assert set(all_data)=={(K,h,n) for K,h in [('0.15','0.4'),('0.18','0.3'),
                                              ('0.26','0.3')] for n in (3,4)}
    table=[]
    for (K,h,n),rows in sorted(all_data.items()):
        C=counts(rows)
        table.extend((K,h,n,a,b,*v) for (a,b),v in C.items())
        print(K,h,n,'q=0',C[0,0][:2],'min count',min(v[0] for v in C.values()),
              'max count',max(v[1] for v in C.values()),
              'max second ratio',max(v[3] for v in C.values()),
              'min first share',min(v[4] for v in C.values()))
    assert len(table)==75
    for K,h,n,a,b,lo,hi,second,ratio,first in table:
        if n==3:
            assert Q(lo)>Q('1.00523')
        else:
            assert Q(hi)<Q('1.00513')
            assert Q(first)>Q('0.9974') and Q(ratio)<Q('0.226')
            assert Q(second)<Q('0.00257')
    with (HERE/'counts.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(('K','h','n','a','b','count_lower','count_upper',
                         'second_power_upper','second_ratio_upper','first_share_lower'))
        writer.writerows(table)


if __name__=='__main__':
    run()
