"""Batch statistics for the three directional decrements at common K and h."""
from collections import defaultdict
from csv import DictReader
from math import sqrt,log1p
from statistics import mean,stdev
from pathlib import Path
home=Path(__file__).resolve().parent
obs=defaultdict(list)
first=defaultdict(list)
seen=set()
for p in sorted((home.parent/'winding').glob('replicas*.csv'))+sorted(home.glob('shape*.csv')):
    with p.open() as f:
        for row in DictReader(f):
            n,g,N,a,b,c,seed=[int(row[k]) for k in ('n','g','steps','first','second','repeat','seed')]
            assert seed not in seen
            seen.add(seed)
            if n not in (4,8,12): continue
            j=int(row.get('r','1'))
            assert N==8192 and int(row['warm'])==1024 and 0<=a<=N//2 and 0<=b<=N//2 and 0<=c<=N
            obs[n,g,j].append((a+b+c)/(2*N))
            first[n,g,j].append(2*(a-b)/N)
def se(z):
    return stdev(z)/sqrt(len(z))
def one(z):
    p=mean(z)
    return -.5*log1p(-p),se(z)/2/(1-p)
assert len(obs)==36 and all(len(o)==32 for o in obs.values())
print("K=.221654626. Same h=g/n^2.48 at each step. 32 chains of 8192 pairs, two bond draws per retained pair.")
print("A=W(n,n,n); B=W(2n,n,n)/2; C=W(2n,2n,n)/4; f=A/(A+B+C). Error on f accounts for shared numerator.")
print(" n  g    A         se         B         se         C         se       f         se        z(f=1/3)   max|split|")
for n in (4,8,12):
    for g in (0,1,2,4):
        (a,x),(b,y),(c,z)=[(u/2**(j-1),v/2**(j-1)) for j in (1,2,3) for u,v in [one(obs[n,g,j])]]
        f=a/(a+b+c)
        err=sqrt((b+c)**2*x*x+a*a*(y*y+z*z))/(a+b+c)**2
        split=max(abs(mean(t))/se(t) for j in (1,2,3) for t in [first[n,g,j]])
        print(f"{n:2} {g:2} "+' '.join(f'{val:.7f}' for val in (a,x,b,y,c,z,f,err))+f' {(f-1/3)/err:9.2f} {split:9.2f}')
print("z is a descriptive standardized difference only. Split uses first-draw half-chain contrasts.")
print("No bound on equilibration or finite-size bias. These scaled fields are an exploratory grid, not the fixed-field limit.")
