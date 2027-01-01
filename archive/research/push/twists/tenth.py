"""Rational proof constants and integer side-three test, run python3 tenth.py."""
from fractions import Fraction as F
from check import trace
from math import prod
def g(x):return 1+2*x*x/(1-2*x)
def h(x):return 2*x*(1-x)*g(x)
q=F(1,10)
assert h(q)==F('.1845') and h(h(q))<F('.334')
assert F('2.5')*g(F('.185'))<F('2.78')
assert F('5.56')*g(F('.334'))<F('9.5')
assert F('.185')**2/F('.63')<F('.055')
r=[[1-2*F(x) for x in v] for v in [
    ['.1']*3,['.0125','.185','.185'],['.0278','.055','.334'],['.095']*3]]
for i in range(3):
    l=prod(r[i])**2/r[i][i]
    m=r[i][i]*prod(r[i+1])
    print('step',i+1,'product and doubled lower bounds',l,m)
    assert min(l,m)>F(1,6)
assert 6*(1+F(4,2)+F(16,4))*F(8,7)==48
for a,b in [(5,4),(4,3),(7,5),(10,7),(13,9),(3,2)]:
    z,w=trace(a,b,3,0,0,[3])[3]
    x=F(z-w,2*z)
    print(a,b,'q %.9g'%x,'passes' if x<=q else 'inconclusive')

