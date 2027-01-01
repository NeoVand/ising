"""Zero-field cubic transfer-band pressure mismatch by the finite-lattice method.

Standard library only. Arithmetic is over the integers and fractions.
Uses open transverse rectangles, with no polygon or branch input.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
import sys

def edges(a, b):
    return [(1 << i) | (1 << (i + d))
            for i in range(a*b)
            for d in ([1] if i % a < a - 1 else []) + ([a] if i + a < a*b else [])]

def boundaries(graph, k):
    """Coefficient of t^k in product over edges (1 + t x_i x_j)."""
    counts = [Counter() for _ in range(k+1)]
    counts[0][0] = 1
    for e in graph:
        for d in range(k, 0, -1):
            for mask, mult in counts[d - 1].items():
                counts[d][mask ^ e] += mult
    return [list(c.items()) for c in counts]

def matrix_product(row, mat):
    ans = [0] * len(row)
    for c, r in zip(row, mat):
        if c:
            for j, v in enumerate(r):
                ans[j] += c * v
    return ans

def log_cluster(n, k, masks, parity):
    """Log determinant of the eigenvalue cluster at one of T/t^parity.

    Excludes the overall product of cosh factors. In the Walsh basis the
    matrix at zero is a projection, of rank one or n. The invariant-graph
    equation T [I;Y] = [I;Y] Z determines Y and Z by Taylor recursion.
    """
    top = [0] if parity == 0 else [1 << k for k in range(n)]
    m = len(top)
    ident = [[int(i == j) for j in range(m)] for i in range(m)]
    W = [dict(zip(top, ident))]
    Z = [ident]
    # Push each known coefficient of W to future coefficients of T W.
    rhs = [{} for _ in range(k+1)]
    for j in range(k):
        for col, row in W[j].items():
            for d in range(k-j+1):
                for mask, count in masks[d]:
                    i = col ^ mask
                    order = j + d + i.bit_count() - parity
                    if j < order <= k:
                        acc = rhs[order].setdefault(i, [0]*m)
                        for u, x in enumerate(row):
                            acc[u] += count * x
        h = j + 1
        acc = rhs[h]
        Z.append([acc.pop(i, [0]*m) for i in top])
        if h < k:
            for d in range(1, h):
                for i, row in W[h-d].items():
                    v = matrix_product(row, Z[d])
                    dest = acc.setdefault(i, [0]*m)
                    for u, x in enumerate(v):
                        dest[u] -= x
            W.append({i: row for i, row in acc.items() if any(row)})
    # t Z' = A Z gives tr A = t (log det Z)'.
    A = [None]
    logdet = [Q(0)]
    for h in range(1, k+1):
        mat = [[h*x for x in row] for row in Z[h]]
        for d in range(1, h):
            for i, row in enumerate(A[h-d]):
                v = matrix_product(row, Z[d])
                for u, x in enumerate(v):
                    mat[i][u] -= x
        A.append(mat)
        logdet.append(Q(sum(mat[i][i] for i in range(m)), h))
    return logdet

def defect(a, b, k):
    graph = edges(a, b)
    masks = boundaries(graph, k)
    even, odd = (log_cluster(a*b, k, masks, p) for p in (0,1))
    result = [Q(0)] * (k+1)
    for h in range(1, k+1):
        scalar = Q(len(graph),h) if h % 2 == 0 else Q(0)
        result[h] = scalar + (1 - Q(a*b,2))*even[h] + Q(1,2)*odd[h]
        if h % 2:
            assert result[h] == 0
    return tuple(result)

@cache
def linked(a, b, k):
    if a < b:
        return linked(b, a, k)
    result = list(defect(a,b,k))
    for x in range(1, a+1):
        for y in range(1, b+1):
            if (x,y) != (a,b):
                small = linked(x,y,k)
                for h in range(k+1):
                    result[h] -= (a+1-x)*(b+1-y)*small[h]
    assert all(result[h] == 0 for h in range(min(2*(a+b-2), k+1)))
    return tuple(result)

def run(k):
    print("Box contributions, per orientation")
    print("size", *(f"t^{h}" for h in range(2,k+1,2)))
    total = [Q(0)]*(k+1)
    for s in range(2, k//2 + 3):
        for b in range(1,s//2 + 1):
            a = s-b
            c = linked(a,b,k)
            print(f"{a}x{b}", *c[2::2], flush=True)
            for h in range(k+1):
                total[h] += (1 if a == b else 2)*c[h]
    print("per-site", *total[2::2])

if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 8)
