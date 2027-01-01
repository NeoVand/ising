"""Ball arithmetic for the planar term and a rigorous lower bound (requires python-flint)."""
from math import comb
from flint import arb, ctx

ctx.prec = 200
N = 128
walks = [sum(comb(n,k)**2*comb(2*k,k) for k in range(n+1)) for n in range(N+1)]
closed = [sum(comb(n,k)*(-3)**(n-k)*walks[k] for k in range(n+1)) for n in range(N+1)]
assert closed[:5] == [1,0,6,12,90]
assert all(0 <= a <= 6**n for n,a in enumerate(closed))


def planar(j):
    c,s = (2*j).cosh(), (2*j).sinh()
    t = c**3 + s**3
    dt = 6*c*s*(c+s)
    z = s/(2*t)
    ratio = 6*z
    assert 0 < ratio < 1
    tail = ratio**(N+1)/(1-ratio)
    w = [closed[i]*z**i for i in range(1,N+1)]
    logsum = sum(term/i for i,term in enumerate(w,1)) + arb(0, tail/(N+1))
    series = sum(w) + arb(0, tail)
    phi = arb(2).log() + (t.log()-logsum)/2
    rho = (dt/t - (2*c/s - dt/t)*series)/6
    return phi, rho


K = arb(221654626)/10**9
J = ((3*K).cosh()/K.cosh()).log()/4
g = (2*K.cosh()).log()+J
phi1,_ = planar(J)
phi2,rho = planar(2*J)
d2 = g+phi2-phi1
u,v = K.tanh(),J.tanh()
a,b = ((3*K).tanh()+u)/4, (3*u-(3*K).tanh())/4
assert 0 < 6*(2*J).tanh() < 1 and 0 < 3*rho**2 < 1 and b > 0
r = a*a*(1+5*rho+3*rho**2)-a*b*(2*rho+12*rho**2)+b*b*rho**2
assert u**2 < r < 1
w = r*v/(1+r*v)


def gain(x,y):
    return 3*y*y*x*(1/r-1)+y**3*(1/r**3-1)


A = gain(1-w,w)
B = gain((1-w)*(1-w**2)/(1+A),w*(1-w)**2/(1+A))
bound = g+3*J.cosh().log()+3*(1+r*v).log()+(1+A).log()+(1+B/(1+B)**3).log()
print("K = 221654626/10^9.  Closed-walk series through order",N)
for name,val in [('J',J),('rho',rho),('D2',d2),('r',r),('A',A),('B',B),('D3 lower bound',bound)]:
    print(name, val)
assert bound > arb(77554426)/10**8
print("p > 0.77554426 at the stated rational K, conditional on the written analytic inequalities.")

from pathlib import Path
logfile = Path(__file__).with_name("cylinder.txt")
ratios = [int(line.split()[2]) for line in logfile.read_text().splitlines()]
assert len(ratios) == 16 and min(ratios) == 18108
assert (-2*K).exp() < arb(42069)/65536
upper = 3*K + (arb(min(ratios))/1000).log()/25
print("5 by 5 cylinder upper bound", upper)
assert upper < arb(78081804)/10**8
print("At this K, 0.77554426 < p < 0.78081804 by the two written bounds.")
