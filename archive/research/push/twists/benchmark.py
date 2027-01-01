# /// script
# dependencies = ["python-flint>=0.8"]
# ///
from pathlib import Path
import sys
sys.path.append(str(Path(__file__).resolve().parents[2]/'closure'))
from pressure import *
from check import trace
ctx.prec=1200
def enclosing(x,y,digits=21):
 def fmt(z):
    return ("-" if z<0 else "")+str(abs(z)//10**digits)+"."+str(abs(z)%10**digits).zfill(digits)
 return fmt(int((x*10**digits).lower().floor().unique_fmpz())),fmt(int((y*10**digits).upper().ceil().unique_fmpz()))
for a,b in [(101,99),(21,19),(11,9),(6,5),(3,2),(2,1)]:
 z=[trace(a,b,3,i,j,[3])[3][k] for i,j,k in [(0,0,0),(0,0,1),(0,1,1),(1,1,1)]]
 x=(arb(z[0])-z[1])/(2*z[0])
 K=(arb(a)/b).log()/2
 L,U,_,_=bound(moments(K,rows()))
 L+=3*K+arb(2).log()
 U+=3*K+arb(2).log()
 p=[arb(v).log()/27-3*arb(a*b).log()/2 for v in z]
 m=(p[0]+3*p[1]+3*p[2]+p[3])/8
 if x<arb(1)/32:
    r=16*x*x/27
    assert m-r<L and m+r>U and p[0]-U>r
 print(a,b,x.str(10,radius=False),m.str(20,radius=False),*enclosing(L,U),*enclosing(m-U,m-L),*enclosing(p[0]-U,p[0]-L))
