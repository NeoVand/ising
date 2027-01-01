"""Exact combinatorial certificates for the cubic turn determinant obstruction.

Only Python's standard library is needed. A signed letter pair -xy denotes
the inverse of the xy matrix, with no scalar factor. Each of the six arc
substitutions below introduces one scalar factor of -1.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product

D = "aAbBcC"
def rotate(v, i):
    return v[i:] + v[:i]

def rotations(v):
    return {rotate(v, i) for i in range(len(v))}

def balanced(v):
    return all(v.count(x) == v.count(x.upper()) for x in "abc")

def words(k):
    """All rooted oriented nonbacktracking closed walks, cyclic at the root."""
    def visit(s, p):
        if len(s) + sum(map(abs, p)) > k:
            return
        if len(s) == k:
            if s[0] != s[-1].swapcase():
                yield s
            return
        for i, x in enumerate(D):
            if s and x == s[-1].swapcase():
                continue
            q = p.copy()
            q[i // 2] += 1 if i % 2 == 0 else -1
            yield from visit(s+x, q)
    return set(visit("", [0, 0, 0]))

def vertices(w):
    return len({tuple(w[:i].count(x) - w[:i].count(x.upper()) for x in 'abc')
                for i in range(len(w))})

def arcs(w):
    return tuple(a+b for a, b in zip(w, rotate(w, 1)))

def inverse(seq):
    return tuple("-"+x for x in reversed(seq))

short = set()
for k in [4, 6, 8]:
    W = words(k)
    simple = sum(vertices(w) == k for w in W)
    print('length', k, 'rooted', len(W), 'simple', simple, 'polygons/site', F(simple,2*k))
    if k < 8:
        assert simple == len(W)
        short.update(arcs(w) for w in W)
assert {edge for w in short for edge in w} == {a+b for a in D for b in D if a != b.swapcase()}
assert len(W) == 4584 and simple == 3312
print('exact Ising coefficient at 8', F(simple,16) - 3*6 - F(3,2))

def orbit(w):
    out = set()
    for axes in permutations("abc"):
        for directions in product(*[(x,x.upper()) for x in axes]):
            t = str.maketrans(D, ''.join(x+x.swapcase() for x in directions))
            out.update(rotations(w.translate(t)))
    return out

used = set()
def register(W0, size):
    assert len(W0) == size and W0 <= W and not (used & W0)
    used.update(W0)

for w, n in [('ABAbaBab',96), ('ABCbcBab',192), ('ABabABab',24)]:
    assert any(t[:4] in short and t[4:] in short for t in rotations(arcs(w)))
    register(orbit(w), n)
    print('two square products', w, n)

def check_pair(first, second, n, m, swaps):
    path = arcs(first)
    for left, right in swaps:
        x, y = tuple(left.split()), tuple(right.split())
        assert x+y in short
        path = next(q for q in rotations(path) if q[:len(x)] == x)
        path = inverse(y) + path[len(x):]
    assert path in rotations(inverse(arcs(second))) and len(swaps) % 2 == 1
    register(orbit(first), n)
    register(orbit(second), m)
    print('opposite mean traces', first, second, n, m)

check_pair('AABabCac','ACaacBAb',384,384,[
    ('AB Ba ab', 'bA'), ('bC Ca ac','cB BA Ab'), ('cA AA','AC Ca aa ac')])
check_pair('AABabbaB','AbAbaaBB',96,192,[
    ('bb ba aB','BB BA Ab'), ('AB Ba ab','bA'), ('BA AA','Ab ba aa aB')])

def square(p,q):
    return p+q+p.swapcase()+q.swapcase()

for p in 'abc':
    group = set()
    for q,s in permutations([x for x in D if x.lower()!=p],2):
        w = square(p,q)+square(p.swapcase(),s)
        assert vertices(w) == 7
        group.update(rotations(w))
    register(group, 96)
    print('Gram bound', p, len(group))

leftover = len(W-used)
assert leftover == 2928
upper = F(-312 + (192-96) + 3*8*4 + leftover, 16)
assert upper == F(351,2)
print('other rooted words', leftover, 'upper bound', upper, 'gap', F(375,2)-upper)
print('continuity constant', F(312*14+480*21+288*14+4584*8,16))

# Exact scalar saturation, classification, and optimal eighth coefficient.
Y = {'AB':0, 'AC':2, 'Ab':1, 'Ac':1, 'BA':1, 'BC':3, 'Ba':0, 'Bc':1,
     'CA':2, 'CB':1, 'Ca':0, 'Cb':3, 'aB':0, 'aC':3, 'ab':3, 'ac':0,
     'bA':3, 'bC':0, 'ba':0, 'bc':0, 'cA':0, 'cB':0, 'ca':0, 'cb':0}
def phase(blocks):
    return sum(Y.get(e,0) for e in blocks) % 4

turns = sorted({e for w in short for e in w if e[0]!=e[1]})
assert turns == sorted(Y)
assert all(phase(w) == 2 for w in short)
example = 'ABACacab'
assert example in W and set(arcs(example)) <= set(Y) and phase(arcs(example)) == 1
print('scalar saturation at orders 4 and 6, distinct conjugate on',example)

def det(matrix):
    M = [list(map(F,row)) for row in matrix]
    n = len(M)
    assert all(len(row)==n for row in M)
    sign = 1
    for j in range(n):
        k = next(k for k in range(j,n) if M[k][j])
        if j!=k:
            M[j],M[k] = M[k],M[j]
            sign *= -1
        v = M[j][j]
        sign *= v
        for row in M[j+1:]:
            ratio = row[j]/v
            for i in range(j,n):
                row[i] -= ratio*M[j][i]
    return sign

gauge = 'AB AC Ab Ac BA BC Ba CB'.split()
rows = ('ABcaCb ABacbC ABCacb ABaCbc ACaBcb ABCbac ABCabc ACBabc '
        'ABcbaC ABab ACbcaB ACac ACabcB AcBCab AbacBC BCbc').split()
assert all(arcs(w) in short and set(arcs(w)) <= set(turns) for w in rows)
d1 = det([[int(x==k)-int(y==k) for k in D[1:]]+
          [int(x==k)-int(x==k.upper()) for k in 'abc'] for x,y in gauge])
d2 = det([[arcs(w).count(e) for e in turns if e not in gauge] for w in rows])
assert abs(d1)==1 and abs(d2)==2
print('absolute gauge and loop minors',abs(d1),abs(d2))

# z_j = exp(i pi h_j/4) / w_j, h=(1,1,-1). Sum products by
# the powers of w_j. Use 8th roots formally with zeta^4 = -1.
from collections import defaultdict
sums = defaultdict(lambda:[0,0,0,0])
for v in W:
    blocks = arcs(v)
    n = tuple(blocks.count(x+x)-blocks.count(x.upper()*2) for x in 'abc')
    k = (2*phase(blocks)-n[0]-n[1]+n[2])%8
    sums[n][k%4] += 1 if k < 4 else -1
actual = {n:values for n,values in sums.items() if any(values)}
targets = [[-984,0,0,0],[0,-128,0,128],[-8,0,0,0]]
expected = {n:targets[sum(map(abs,n))] for n in product([-1,0,1],repeat=3) if sum(map(abs,n))<3}
assert actual == expected
print('scalar trace Laurent coefficients by exponent norm 0,1,2:',targets)
print('sharp scalar g8 = 135/2 + 48 sqrt(2)')
