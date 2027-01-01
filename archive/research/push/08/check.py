"""Check the explicit crossover constants by rational comparisons."""
from fractions import Fraction as F
from math import factorial
# Convexity reduces -log(1-6q)+48q² <= 14q on [0,1/10] to q=1/10.
q = F(1,10)
x = 14*q-48*q*q
s = sum(x**j / factorial(j) for j in range(6))
assert s > 1/(1-6*q)
print('exp(14q−48q²) lower',s,'required',1/(1-6*q))
assert 1-2*q+2*q*q == F(41,50)
# Show every L >= 214ℓ passes via 2F_L ≤ (224/9.5)(.95)^(L/(2ℓ)).
for k in range(1000):
    if F(448,19)*F(19,20)**k <= q:
        print('all sizes pass for L >=',2*k,'times first witness')
        assert k==107
        break
def g(x):
    return 1+2*x*x/(1-2*x)
def f(x):
    return 2*x*(1-x)*g(x)
for nxt in map(F,['.08870','.05767','.01740','.00128']):
    b=f(q)
    c=f(b)
    d=q*q/(1-2*q)
    e=2*d*(1-d)*g(b)
    u=2*e*(1-e)*g(c)
    print('dyadic check',float(u),'<=',nxt)
    assert u <= nxt
    q=nxt
assert 8*(6*q/(1-6*q)+48*q*q) < F(9,100)
print('all sizes pass for L >= 16 times first witness')
