# /// script
# requires-python = ">=3.11"
# dependencies = ["python-flint>=0.8,<0.9"]
# ///
"""Arb ball enclosure of the bulk pressure, conditional on the 34 input rows.
Run uv run unified/enclose.py. Node optimality is irrelevant to the certificate.
"""
from csv import DictReader
from hashlib import sha256
from math import comb
from pathlib import Path
from flint import arb,ctx

ctx.prec=640
here=Path(__file__).resolve().parent
K=arb('0.221654626')
h=arb('0.10')
q=(-2*h).exp()
G={0:arb(1)}
for row in (here/'G34.txt').read_text().splitlines():
    i,a=row.split()
    G[int(i)]=arb(a)+arb(0,'1e-45')
assert list(G)==list(range(35))

def verify_input(path):
    assert sha256(path.read_bytes()).hexdigest()=='0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5'
    b={j:[] for j in range(1,35)}
    with path.open() as f:
        for row in DictReader(f):
            j=int(row['n'])
            assert int(row['k'])==len(b[j])
            b[j].append(int(row['b_nk']))
    y=(-4*K).exp()
    exact={}
    for j in range(1,35):
        v=arb(0)
        for a in reversed(b[j]):
            v=v*y+a
        exact[j]=(1-y)**j*v-comb(2*j,j)//2-sum(comb(2*j,j+k)*exact[k] for k in range(1,j))
        assert G[j].contains(exact[j])
    print('All 34 evaluated moment balls contain independently inverted source values.')

# Convert cos(j theta) moments to moments of x = cos(theta).
M=[sum(comb(j,k)*G[abs(j-2*k)] for k in range(j+1))/2**j for j in range(35)]
def f(x):
    return (1+q*q-2*q*x).log()/2
def fp(x):
    return -q/(1+q*q-2*q*x)

def bound(endpoint,nodes):
    assert len(nodes)==17 and -1<nodes[0] and nodes[-1]<1
    assert all(x<y for x,y in zip(nodes,nodes[1:]))
    # Endpoint once and every interior node twice. Confluent Newton differences.
    points=[arb(endpoint)]+[x for x in nodes for _ in range(2)]
    row=[f(x) for x in points]
    coeff=[row[0]]
    for d in range(1,len(points)):
        row=[fp(points[i]) if d==1 and i%2==1 else
             (row[i+1]-row[i])/(points[i+d]-points[i]) for i in range(len(row)-1)]
        coeff.append(row[0])
    # Horner conversion to ascending powers of x.
    poly=[coeff[-1]]
    for a,t in reversed(list(zip(coeff[:-1],points[:-1]))):
        poly=[a-t*poly[0]]+[poly[k-1]-t*poly[k] for k in range(1,len(poly))]+[poly[-1]]
    assert len(poly)==35
    for x in points:
        assert (sum(a*x**i for i,a in enumerate(poly))-f(x)).contains(0)
    for x in nodes:
        assert (sum(i*a*x**(i-1) for i,a in enumerate(poly) if i)-fp(x)).contains(0)
    return 3*K+h+sum(a*b for a,b in zip(poly,M))

if __name__=='__main__':
    raw=here.parent/'references/ising-lean/data/b_nk_n1_to_34.csv'
    if raw.exists():
        verify_input(raw)
    else:
        print('Using the 34 supplied moments with input radius 1e-45. Source CSV absent.')
    bounds={}
    for line in (here/'nodes.txt').read_text().splitlines():
        t,*xs=line.split()
        bounds[int(t)]=bound(int(t),list(map(arb,xs)))
    lo,hi=bounds[1],bounds[-1]
    assert arb('0.843065683615') < lo < hi < arb('0.843105223343')
    print('Lower polynomial integral plus 3K+h:',lo.str(26))
    print('Upper polynomial integral plus 3K+h:',hi.str(26))
    print('Conditional enclosure: 0.843065683615 < P < 0.843105223343')

