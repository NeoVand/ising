"""Exact checks of the thin winding sector. Run python3 research/winding/algebra.py.

Independently enumerate connected odd Eulerian sets on cubic tori by
edge-simple trails, deduplicate by edge bitmask, and add the disconnected
sets at excess four. Then verify the first three terms of the ratio.

The second check constructs nonzero minors for Bessel limit monomials in
the algebraic obstruction. It only tests a finite illustration of the proof.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb, factorial


def geometry(n):
    def site(x, y, z):
        return (x % n)*n*n + (y % n)*n + z % n

    def xyz(i):
        return (i//(n*n), (i//n) % n, i % n)

    def step(i, axis, sign):
        coord = list(xyz(i))
        coord[axis] += sign
        return site(*coord)

    def edge(i, d):
        return 1 << (3*i + d)

    graph = []
    faces = set()
    for i in range(n**3):
        neighbours = []
        for d in range(3):
            j = step(i, d, 1)
            k = step(i, d, -1)
            neighbours += [(j, edge(i,d), d, 1), (k, edge(k,d), d, -1)]
            for b in range(d):
                l = step(i, b, 1)
                circuit = edge(i,d) | edge(i,b) | edge(j,b) | edge(l,d)
                vertices = sum(1 << v for v in (i,j,l,step(j,b,1)))
                faces.add((circuit,vertices))
        graph.append(neighbours)
    assert len(faces) == 3*n**3
    return graph, faces, site


def odd_sector(n):
    # With at most n+4 edges, n>=5, every connected odd Eulerian set has
    # a tour lifting to displacement (n,0,0) after choosing orientation.
    # Rotate to start at a forward seam crossing. Multiple tours of the
    # same graph, including repeated vertices, are harmless.
    assert n >= 5
    graph, faces, site = geometry(n)
    found = [set() for _ in range(5)]
    distance = [n, 0, 0]

    def visit(i, length, bits):
        slack = n+4-length
        if sum(map(abs,distance)) > slack:
            return
        if distance == [0,0,0]:
            found[length-n].add(bits)
            # A closed tour may still acquire an attached plaquette.
        if not slack:
            return
        for j,bit,axis,step in graph[i]:
            if bits & bit:
                continue
            distance[axis] -= step
            visit(j, length+1, bits | bit)
            distance[axis] += step

    for start in range(n*n):
        j, first, axis, step = graph[start][0]
        assert (axis, step) == (0,1)
        distance[0] -= 1
        visit(j, 1, first)
        distance[0] += 1

    count = list(map(len,found))
    for y,z in product(range(n),repeat=2):
        # The only possible disconnected remainder is a single
        # plaquette disjoint from the vertices of a straight loop.
        straight = sum(1 << site(x,y,z) for x in range(n))
        count[4] += sum(not (straight & vertices) for _, vertices in faces)
    assert count[1] == count[3] == 0
    return count[::2]


def check_box(n):
    c0, c2, c4 = odd_sector(n)
    # 1-P=2*O/E modulo v^(2n), and E=1+3*n^3*v^4+O(v^5).
    measured = [c0, c2, c4-3*n**3*c0]
    predicted = [n**2, 2*n**3*(n-1),
                 n**2*(36*comb(n,4) + 20*n*comb(n-1,2) + 20*comb(n,2)
                       + 8*n*(n-1) - 4*n)]
    assert measured == predicted
    print(n, "odd counts", c0,c2,c4, "half-defect", *measured)


def check_twisted_trace(n):
    """Verify (2) by spin transfer on an n x 2 x 2 periodic tube.

    Evaluate the spin polynomial at v = base. Any relevant coefficient
    counts at most 2^(24n) edge sets, so the base expansion is exact.
    A seam sign flip is a spin reversal at the end of the transfer.
    """
    bits = 24*n + 2
    v = 1 << bits
    # A two-site periodic line has two parallel edges.
    sides = [(0,1),(2,3),(0,2),(1,3)]*2
    states = range(16)
    rows = []
    for s in states:
        bad = sum(((s >> i) ^ (s >> j)) & 1 for i,j in sides)
        row = []
        for t in states:
            diff = bad+(s^t).bit_count()
            row.append((1-v)**diff * (1+v)**(12-diff))
        rows.append(row)
    # Keep the n lowest possible lengths and the following n+1 digits,
    # plus enough extra bits for normalizing the spin sum.
    mask = (1 << (bits*(2*n+1)+8*n)) - 1
    power = [[int(s==t) for t in states] for s in states]
    for j in range(1,2*n+1):
        power = [[sum(row[i]*rows[i][t] for i in states)&mask for t in states]
                 for row in power]
        if j==n:
            even = sum(power[s][s] for s in states) >> (4*n)
            twist = sum(power[s][15-s] for s in states) >> (4*n)
            odd = (even - twist) // 2
    double = sum(power[s][s] for s in states) >> (8*n)
    assert (even**2-double-2*odd*(even-odd)) % (1 << (bits*2*n)) == 0
    assert odd % (1 << (bits*(n+1))) == 4 * v**n
    assert (even**2-double) % (1 << (bits*(n+1))) == 8 * v**n


def check_minors():
    # Group by weighted valuation exactly as in the proof. Test up to
    # four dyadic scales, degree 4 in outputs and degree 3 in v.
    p = 1000003
    assert all(p % d for d in range(2,1001))
    scales, max_power = (1,2,4,8), 80
    factors = [[0]*(max_power+1) for s in scales]
    for row, s in zip(factors,scales):
        for j in range(0,max_power+1,2):
            row[j] = comb(j,j//2)**2 * pow(s,j,p) * pow(factorial(j),-1,p) % p

    @lru_cache(None)
    def monomial(alpha):
        if not any(alpha):
            return [1]+[0]*max_power
        u = next(i for i,a in enumerate(alpha) if a)
        reduced = tuple(a - (i==u) for i,a in enumerate(alpha))
        f, g = monomial(reduced), factors[u]
        return [sum(f[j]*g[k-j] for j in range(k+1)) % p
                for k in range(max_power+1)]

    groups = defaultdict(list)
    for alpha in product(range(5), repeat=len(scales)):
        if sum(alpha) <= 4:
            weight = sum(s*i for s,i in zip(scales,alpha))
            row = monomial(alpha)
            groups[weight].extend(([0]*j + row)[:max_power+1] for j in range(4))
    highest = 0
    for weight, rows in groups.items():
        pivots = {}
        for row in rows:
            for j,c in enumerate(row):
                if c:
                    if j not in pivots:
                        inv = pow(c,-1,p)
                        pivots[j] = [a*inv % p for a in row]
                        break
                    for k in range(j,max_power+1):
                        row[k] = (row[k] - c*pivots[j][k]) % p
            else:
                raise ArithmeticError((weight,'dependent columns'))
        highest = max(highest, max(pivots))
    print("Bessel limit checks modulo",p,"scales",scales)
    print("Weights",len(groups),"independent columns across groups",
          sum(map(len,groups.values())),"highest Taylor row needed",highest)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Keep assertions enabled')
    print('Coefficients at v^n, v^(n+2), v^(n+4). Half-defect is (1-P_n)/2.')
    for n in (5,6,7):
        check_box(n)
    for n in (2,3,4,5,6):
        check_twisted_trace(n)
    print('Direct spin traces on n x 2 x 2 tubes, n=2..6: (2) through degree 2n-1 passed.')
    check_minors()
