"""Equal-size field-perturbation certificate and exact small-graph checks.

Python 3 standard library. No Lean build or simulation is needed. Regenerates
the working draft's plot data from Appendix A.3 and the 34 published rows.
"""
import csv
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, cosh, exp, fsum, log
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "references/ising-lean/data/b_nk_n1_to_34.csv"
FIRST = [[1, 1, 1], [3, 6, 9, 8, 7], [10, 30, 60, 85, 105, 84, 64]]


def log_bounds(x, n=24):
    """Rational enclosure via log x = 2 atanh((x-1)/(x+1)) for x>=1."""
    z = (F(x) - 1) / (F(x) + 1)
    assert 0 <= z < 1
    lo = 2 * sum(z**(2*i+1) / (2*i+1) for i in range(n))
    return lo, lo + 2*z**(2*n+1) / ((2*n+1)*(1-z*z))


def first_three(y):
    """Independent reconstruction using boxes of at most four spins, Eq. A.13."""
    g = [F(0)] * 4
    for dims, weight in [((1,1,1),10), ((1,1,2),-15), ((1,1,3),3), ((1,2,2),3)]:
        sites = list(product(*(range(n) for n in dims)))
        Q = [F(0)] * 4
        for k in range(4):
            for subset in combinations(sites,k):
                pairs = sum(sum(abs(x-j) for x,j in zip(a,b))==1
                            for a,b in combinations(subset,2))
                Q[k] += y**(3*k-pairs)
        H = [F(0)] * 4
        for r in range(1,4):
            H[r] = r*Q[r] - sum(H[i]*Q[r-i] for i in range(1,r))
            g[r] -= weight*H[r]
    return [(comb(2*n,n)//2 + sum(comb(2*n,n+i)*g[i] for i in range(1,n+1)))
            / (4**n*n) for n in range(1,4)]


def coefficients(y, rows):
    return [sum(c*y**k for k,c in enumerate(row))*((1-y)/4)**n/n
            for n,row in enumerate(rows,1)]


def certificate():
    y, w, q, b = F(1,3), F(3,4), F(7,8), 128
    c = first_three(y)
    assert c == coefficients(y, FIRST)
    l3_upper = log_bounds(3)[1]
    d_lower = log_bounds(F(4,3))[0]/2 + sum(x*(1-w**i) for i,x in enumerate(c,1))
    cube_lower = d_lower - 18*l3_upper/(4*b)
    scattered_upper = (l3_upper/2)**2/(2*q*q)
    assert cube_lower > F(2323,10000)
    assert scattered_upper < F(1971,10000)
    assert cube_lower - scattered_upper > F(352,10000)
    print("Exact inequalities passed, using four finite boxes and rational bounds on log.")
    print("D3, cube lower, scattered upper, gap lower (rounded):",
          *(f"{float(z):.10f}" for z in (d_lower,cube_lower,scattered_upper,cube_lower-scattered_upper)))


def plot_data():
    rows = [[] for _ in range(34)]
    with DATA.open() as f:
        for row in csv.DictReader(f):
            n, k, c = map(int, (row["n"], row["k"], row["b_nk"]))
            assert k == len(rows[n-1])
            rows[n-1].append(c)
    assert rows[:3] == FIRST
    coeff = [float(x) for x in coefficients(F(1,3), rows)]
    assert min(coeff) >= 0
    with (ROOT/"paper/field-bounds.dat").open("w") as f:
        print("h scatter cube3 cube34",file=f)
        for i in range(81):
            h = i/100
            w = cosh(h)**-2
            def lower(r):
                return max(0, log(cosh(h)) + fsum(x*(1-w**j) for j,x in enumerate(coeff[:r],1))
                           - 18*log(3)/(4*128))
            print(f"{h:.2f} {h*h/(2*(7/8)**2):.10f} {lower(3):.10f} {lower(34):.10f}",file=f)


def graph_check():
    # Every assignment, every reveal set on one open cube. No thermodynamic estimate.
    pts = list(product(range(2), repeat=3))
    edges = [(i,j) for i,j in combinations(range(8),2)
             if sum(abs(a-b) for a,b in zip(pts[i],pts[j])) == 1]
    configs = list(product((-1,1), repeat=8))
    for K,h in [(0,0.2),(.22,-.15),(.5,.35)]:
        e = [K*sum(x[i]*x[j] for i,j in edges) for x in configs]
        def weights(u):
            a = [exp(z+u*sum(x)) for x,z in zip(configs,e)]
            return [z/fsum(a) for z in a]
        p,r = weights(0), weights(h)
        full = fsum(a*log(a/b) for a,b in zip(p,r))
        D = []
        for v in range(9):
            ds = []
            for V in combinations(range(8),v):
                groups = {}
                for x,a,b in zip(configs,p,r):
                    pair = groups.setdefault(tuple(x[i] for i in V),[0.,0.])
                    pair[0] += a
                    pair[1] += b
                dv = fsum(a*log(a/b) for a,b in groups.values())
                ds.append(dv)
                if v<8:
                    assert (full-dv)/(8-v) >= h*h/(2*cosh(3*K+abs(h))**2)-1e-12
            D.append(fsum(ds)/len(ds))
            if 0<v<8:
                q = v/8
                assert (full-D[v])/(8-v) <= h*h/2*min(q**-2,1/(q*(1-q)))+1e-12
        mid = next(v for v,d in enumerate(D) if d>=full/2-1e-12)
        assert abs(full-D[-1]) < 1e-12 and all(a<=b+1e-12 for a,b in zip(D,D[1:]))
        assert full/(2*log(1+exp(6*K+2*abs(h)))) <= mid
        assert mid <= min(8, ceil(64*h*h/full))
        if K == 0:
            assert mid == 4
            assert all(abs(d-v*log(cosh(h))) < 1e-12 for v,d in enumerate(D))
        print(f"Open cube K={K:g} h={h:g}, 256 visible sets, 256 spin states, half-KL at {mid} reveals.")


if __name__ == "__main__":
    certificate()
    graph_check()
    plot_data()
