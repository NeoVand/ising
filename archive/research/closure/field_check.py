# /// script
# dependencies = ["python-flint>=0.8"]
# ///
"""Exact rational coefficient tests and Arb diagnostics for the field constructions."""
from math import factorial, comb
from itertools import product
from collections import Counter
from flint import arb, arb_series, ctx, fmpq as Q, fmpq_series
from pressure import rows

def return_bound():
    b=sum(Q(comb(2*j,j)*sum(comb(j,i)**2*comb(2*i,i) for i in range(j+1)),6**(2*j))
          for j in range(65))
    assert b<Q(8,5)
    print('Partial return sum at 1/6 through length 128',float(arb(b)))

def heat():
    # Sum all contractions between three distinct sites, including odd legs.
    M=16
    ctx.cap=M+1
    s=Q(13,10)
    m=Q(2,5)
    g,h,k=Q(1,7),Q(-2,13),Q(3,8)
    z=fmpq_series([0,1])
    P=(-z*z/2).exp()*((1+m)*(s*z).exp()+(1-m)*(-s*z).exp())/2
    deriv=[P[i]*factorial(i) for i in range(M+1)]
    heat=[Q(0)]*(M+1)
    for i in range(M+1):
        for j in range(M+1-i):
            for l in range(M+1-i-j):
                heat[i+j+l]+=g**i*h**j*k**l*deriv[i+j]*deriv[i+l]*deriv[j+l]/(
                    factorial(i)*factorial(j)*factorial(l))
    # Invert the full matrix and enumerate all eight spin assignments instead.
    x,y,w=g*z,h*z,k*z
    det=1+2*x*y*w-x*x-y*y-w*w
    total=fmpq_series([0])
    for a,b,c in product([-1,1],repeat=3):
        t=3-x*x-y*y-w*w+2*(a*b*(y*w-x)+a*c*(x*w-y)+b*c*(x*y-w))
        total+=(s*s*(3-t/det)/2).exp()*(1+m*a)*(1+m*b)*(1+m*c)/8
    diff=total.log()-det.log()/2-fmpq_series(heat).log()
    assert diff.prec==M+1 and all(diff[i]==0 for i in range(M+1))
    print('Rational three-site heat identity, link orders 0 through',M,'PASS')

def check_estimates(p,endpoint,C):
    for n in range(1,p.prec+1):
        est=sum(p[j]*Q(n-j,n) for j in range(n))
        assert abs(est-endpoint)<C/n
    return float(est-endpoint), float(C/n)

def finite():
    ctx.cap=100
    ctx.prec=1400
    size=8
    z=arb_series([0,1])
    # Side-two periodic cube with parallel bonds and a side-two plus box.
    patterns=Counter()
    cuts=Counter()
    for spin in product([-1,1],repeat=size):
        score=[0]*4
        for k in range(8):
            score[k.bit_count()]+=sum((-1)**(i&k).bit_count()*v for i,v in enumerate(spin))**2
        patterns[(sum(spin),tuple(score))]+=1
        minus=spin.count(-1)
        boundary=3*minus+sum(spin[i]!=spin[i|j] for i in range(8) for j in [1,2,4] if not i&j)
        cuts[(minus,boundary)]+=1
    for kval in ['0.10','0.221654626','0.5']:
        K=arb(kval)
        x=arb(1)/1024
        a=[6-4*j for j in range(4)]
        b=sum(comb(3,j)/(1-x*a[j]) for j in range(4))/size
        s2=K/(x*b)
        R=b-1+6*x*b
        assert 16*R<1
        B=s2*R*(1+R)/(1-16*R)
        L=2*(size*B).sqrt()+8*B+1
        C=L+4*B
        field=L*(1-z)
        f4=(1-z)**4
        V=[1-b+b*x*v for v in a]
        U=[s2*(1-f4)*v/(1-f4*v) for v in V]
        total=sum(c*(field*m+sum(u*i for u,i in zip(U,t))/(2*size)).exp()
                  for (m,t),c in patterns.items())
        target=sum(c*(K*sum(u*i for u,i in zip(a,t))/(2*size)).exp()
                   for (m,t),c in patterns.items()).log()/size+s2*(1-b)/2
        p=total.log()/size
        assert p.prec==100
        print(kval,'periodic, field link, n=100, signed error and bound',
              *check_estimates(p,target,C))
        alpha=(-2*K).exp().acos()
        target=sum(c*(-2*K*j).exp() for (m,j),c in cuts.items()).log()/size
        for start,d in [('independent',-alpha),('frozen',arb.pi()/2-alpha)]:
            L=6*abs(d)
            field=L*(1-z)
            weight=(alpha+d*(1-z)**2).cos()
            p=sum(c*(field*(size-2*m)).exp()*weight**j for (m,j),c in cuts.items()).log()/size
            # 12 internal and 24 external edges for this plus box.
            assert p.prec==100
            print(kval,'plus box',start,'n=100, signed error and bound',
                  *check_estimates(p,target,L+9*abs(d)))

def bulk():
    tab=rows()
    ctx.cap=70
    ctx.prec=1200
    z=arb_series([0,1])
    print('independent branch using 34 rows, K  mean35 mean70 2*mean70-mean35  radius70')
    for k in ['0.10','0.15','0.2043803','0.221654626','0.30','0.5']:
        K=arb(k)
        alpha=(-2*K).exp().acos()
        L=6*alpha
        H=L*(1-z)
        y=(alpha*(2*z-z*z)).cos()**2
        ch=H.exp()+(-H).exp()
        w=(1-y)/(ch*ch)
        p=ch.log()
        wp=arb_series([1])
        for i in range(1,35):
            b=arb_series([0])
            for a in reversed(tab[i]): b=b*y+a
            wp*=w
            p-=wp*b/i
        assert p.prec==70
        def mean(n):
            return 3*K+sum(p[j]*Q(n-j,n) for j in range(n))
        vals=[mean(35),mean(70),2*mean(70)-mean(35),12*alpha/70]
        assert all(x.rad()<arb('1e-60') for x in vals)
        print(k,*[x.str(16,radius=False) for x in vals])

if __name__=='__main__':
    return_bound()
    heat()
    finite()
    bulk()

