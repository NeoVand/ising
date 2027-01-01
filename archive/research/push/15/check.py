"""Check the new Parseval step against the existing integer transfer routine."""
from pathlib import Path
import runpy
from fractions import Fraction as F
from itertools import product
trace=runpy.run_path(str(Path(__file__).resolve().parents[1]/'twists'/'check.py'))['trace']
assert (1-F(15,64))**2-F(50,4096)>F(57,100)
assert (1+F(21,10)**2/2+F(25,4))*F(32,31)/F(57,100)<18
assert 3/(2*(1-F(6,64))**2)<2
for a,b in ((101,99),(21,19),(11,9),(6,5),(3,2),(2,1)):
    Z={i:trace(a,b,3,*i,[3,6]) for i in product((0,1),repeat=2)}
    norm=Z[0,0][3][0]
    S,T=[F(sum(sum(z[l]) for z in Z.values()),8*norm**(l//3)) for l in (3,6)]
    q=F(norm-Z[0,0][3][1],2*norm)
    Y=sum(F(sum(z[3]),2*norm)**2 for z in Z.values())/4
    assert 0<=Y-S*S<=2*q*q and 0<=Y-T<=2*q*q
    assert abs(T-S*S)<=2*q*q
    print(a,b,'passes both one-step bounds','passes certificate threshold',q<=F(1,64))
