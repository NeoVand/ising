"""Reproduce the two comparisons from the stored full traces.
All intervals use bounds.py. Interpolation and independent 5x5 gaps
are floating-point diagnostics only.
"""
import math
import csv
import itertools
import hashlib
from fractions import Fraction as Q
from bounds import HERE, S, I, data, full, pressure, exact_interval, trace

pairs = lambda n: itertools.product(range(n),repeat=2)
tau=2*math.pi
f=math.fsum


def read5():
    gaps={}
    with (HERE/'probe5.csv').open() as inp:
        for r in csv.DictReader(inp):
            k=(r['K'],r['h'])
            gaps.setdefault(k,{}).setdefault(int(r['t']),{})[int(r['a']),int(r['b'])]=float(r['gap'])
    alt={}
    for line in (HERE/'lanczos5.txt').read_text().splitlines():
        a=line.split()
        if a[0]=='##':
            b=alt.setdefault((a[4],a[5]),{})
        elif a[0]=='gap':
            b[int(a[1]),int(a[2])]=float(a[3])
    diff=max(abs(table[16][q]-alt[k][q]) for k,table in gaps.items() for q in table[16])
    diff2=max(abs(table[16][q]-table[14][q]) for table in gaps.values() for q in table[16])
    print('Maximum gap differences: t=16 vs Lanczos',diff,'t=16 vs t=14',diff2)
    assert diff<1e-8 and diff2<1e-8
    return {k:t[16] for k,t in gaps.items()}


def interpolation(gaps):
    def lookup(i,j):
        x,y=min(i,5-i),min(j,5-j)
        return gaps[max(x,y),min(x,y)]
    coeff={(a,b):(1+(a>0))*(1+(b>0))/25*f(lookup(i,j)*math.cos(tau*i*a/5)*math.cos(tau*j*b/5)
                                          for i,j in pairs(5)) for a,b in pairs(3)}
    def omega(x,y):
        return f(c*math.cos(x*a)*math.cos(y*b) for (a,b),c in coeff.items())
    assert max(abs(omega(tau*i/5,tau*j/5)-lookup(i,j)) for i,j in pairs(5))<2e-14
    hess=-f(a*a*c for (a,b),c in coeff.items())
    assert hess>0 and abs(hess+f(b*b*c for (a,b),c in coeff.items()))<1e-12
    return omega,hess


def kernel(fun,n,M):
    # M=n includes all images. No image truncation.
    domain=[(tau*i/M,tau*j/M) for i,j in pairs(M)]
    values=[(x,y,math.exp(-n*fun(x,y))) for x,y in domain]
    return {(a,b):2*n*n/(M*M)*f(w*math.cos(a*x+b*y) for x,y,w in values)
            for a,b in pairs(n//2+1) if a>=b}


def outward(v,unit='1e-8'):
    # Exact decimal endpoints in the CSV.
    q=Q(unit)
    def dec(i):
        import decimal
        return format(decimal.Decimal(i)*decimal.Decimal(unit),'f')
    return dec(math.floor(Q(v.l,S)/q)),dec(math.ceil(Q(v.u,S)/q))


def refined_check(rows,band,shifts):
    # Compare with repeated removal of the Perron vector.
    n=int(rows[0]['n'])
    pu=[{(int(r['x']),int(r['y'])):float.fromhex(r[s]) for r in rows}
        for s in ('Un','U2n','U4n')]
    d={(x,y):1-(1+pu[1][2*x%n,2*y%n])/(1+pu[0][x,y])**2 for x,y in pu[0]}
    err=max(abs(d[q]-shifts[q].mid()) for q in d)
    assert err<1e-12
    powers=[]
    for a,b in pairs(n):
        p=[f(t*math.cos(tau*((a*x+b*y)%n)/n) for (x,y),t in U.items())/(n*n) for U in pu]
        assert min(p)>0
        powers.append((math.sqrt(p[2]/p[1]),p[2]**.25))
    # In exact arithmetic each centered extremal nth power lies between
    # these two moments. The deflated calculation is diagnostic only.
    lo,hi=[float(rows[0]['pcyl'])-2*f(r[i] for r in powers)/n**3 for i in (1,0)]
    assert lo<=hi+1e-14 and hi>=band.ends()[0]-1e-13 and lo<=band.ends()[1]+1e-13
    return err,lo,hi


def check_display(K,h,n,cube,cy,rect,band,ratio,lead):
    # Exact decimal comparisons with the pressure table, including
    # both endpoints of the bulk reference.
    shown={
        ('0.15','0.4',3): '348.9 230.2 7.26 6.999 7.001 1.022 1.55',
        ('0.15','0.4',4): '1871.4 1245.4 6.70 6.534 6.535 1.003 1.59',
        ('0.18','0.3',3): '614.8 399.7 30.21 28.51 28.53 1.052 1.72',
        ('0.18','0.3',4): '3930.3 2607.7 37.32 36.00 36.02 1.009 1.66',
        ('0.26','0.3',3): '160.3 104.8 6.27 5.472 5.477 1.042 1.41',
        ('0.26','0.3',4): '637.2 424.1 2.19 1.968 1.979 1.004 1.48'
    }
    a,b,c,l,u,r,g=map(Q,shown[K,h,n].split())
    unit=10**(2*n)
    for target,val,eps in [(a,cube,Q(1,10)),(b,cy,Q(1,10)),(c,rect,Q(1,100))]:
        assert (target-eps)*S < unit*val.l <= unit*val.u < (target+eps)*S
    assert l*S <= unit*band.l <= unit*band.u <= u*S
    assert abs(ratio-float(r))<0.0005 and abs(lead-float(g))<0.005


def run():
    assert hashlib.sha256((HERE/'coefficients.csv').read_bytes()).hexdigest()==(
        '0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5')
    gaps=read5()
    direct=data('integer.csv')
    control=data('traces.csv')
    assert len(direct)==6
    summary=[]
    shifted=[]
    for (K,h,n),rows in direct.items():
        p34,tail=pressure(K,h)
        bulk=p34+I(-tail.u,tail.u)
        pn,cyl,band,shifts=full(rows)
        assert (band-bulk).u<0<(cyl-bulk).l and (pn-cyl).l>0
        compare=control[K,h,n]
        for r,s in zip(rows,compare):
            assert (r['x'],r['y'])==(s['x'],s['y'])
            scale=Q(float.fromhex(s['scale']))/4
            for d in (1,2,4):
                a,b=exact_interval(r,d),trace(s,d)*scale**(d*n)
                assert b.l<=a.l<=a.u<=b.u
        err,lo,hi=refined_check(compare,band,shifts)
        # R_n = 3 p_{n,n,2n} - 2 p_n
        rect=pn+3*(1-shifts[0,0]).ln()/(2*n**3)
        assert (band-rect).l>0
        baseline=(pn-bulk).l//(bulk-band).u
        cylinder=(cyl-bulk).l//(bulk-band).u
        assert baseline>20 and cylinder>13
        fn,curv=interpolation(gaps[K,h])
        single,check,grid=[kernel(fn,n,M) for M in (128,64,n)]
        mesh=max(abs(single[w]/check[w]-1) for w in single)
        assert mesh<1e-10
        predicted=3*single[0,0]/(2*n**3)
        gaussian=3*math.exp(-n*fn(0,0))/(tau*n*n*curv)
        pcorr=(pn-p34).mid()
        ratio=pcorr/predicted
        lead=pcorr/gaussian
        check_display(K,h,n,pn-bulk,cyl-bulk,bulk-rect,bulk-band,ratio,lead)
        for w in single:
            exact=shifts[w]
            assert exact.l>0
            x,y=w
            shifted.append([K,h,n,x,y,*outward(exact,'1e-15'),single[w],grid[w],
                            exact.mid()/single[w],exact.mid()/grid[w]])
        summary.append([K,h,n,*outward(p34,'1e-16'),*outward(tail,'1e-16'),*outward(pn-bulk,'1e-14'),
                        *outward(cyl-bulk,'1e-14'),*outward(band-bulk,'1e-15'),*outward(rect-bulk,'1e-15'),baseline,cylinder,
                        ratio,lead,lo-p34.mid(),hi-p34.mid(),mesh,err])
        print(K,h,n,'cube, cylinder',pcorr,(cyl-p34).mid(),'band',(band-bulk).ends(),
              'gains',baseline,cylinder,'integral, leading',ratio,lead,'max shifts',
              max(abs(shifts[w].mid()/single[w]-1) for w in single),
              max(abs(shifts[w].mid()/grid[w]-1) for w in single))
    with (HERE/'pressure.csv').open('w',newline='') as f1:
        w=csv.writer(f1,lineterminator='\n')
        w.writerow('K,h,n,P34_lower,P34_upper,tail_lower,tail_upper,cube_lower,cube_upper,cyl_lower,cyl_upper,band_lower,band_upper,rect_lower,rect_upper,cube_gain_min,cyl_gain_min,cube_over_integral,cube_over_leading,deflated_low_vs_P34,deflated_high_vs_P34,quadrature_rel_diff,deflation_abs_diff'.split(','))
        w.writerows(summary)
    with (HERE/'shifts.csv').open('w',newline='') as f1:
        w=csv.writer(f1,lineterminator='\n')
        w.writerow('K,h,n,x,y,d_lower,d_upper,integral,grid,d_over_integral,d_over_grid'.split(','))
        w.writerows(shifted)


if __name__=='__main__':
    run()
