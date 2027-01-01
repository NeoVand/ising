# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath>=1.3,<2"]
# ///
"""Square-lattice control at K = 7/20 and h = 0.

Reproduce with uv run unified/planar.py > unified/planar.txt.
The test geometries and K follow Anti Gravity/experiments.py (experiment 2).
This independent implementation uses a one-dimensional product, direct spin
counts, and the first two exponential orders of the averaged residual.
Sector signs follow Cimasoni and Duminil-Copin, arXiv:1209.0951, Thm. 2.2.
The bulk symbol is given in Athanasopoulos and Ueltschi, arXiv:2407.05303,
Eq. (2.7). Integrating it over one angle gives the quadrature below.
These checks use multiprecision arithmetic, not interval arithmetic.
"""
from functools import lru_cache
from math import gcd

from mpmath import mp

PRECISIONS = (90, 130)
SIZES = range(3, 129)
CHECKS = (8, 16, 32, 64, 96, 128)
LABELS = ("square", "doubled", "F", "hat", "average")


def shapes(n):
    """(L,H,b) denotes the periods (L,0),(b,H)."""
    return ((n, n, 0), (2*n, n, 0), (2*n, n, n))


@lru_cache(None)
def histogram(L, H, b):
    """Count all spin assignments by number of opposing nearest neighbors."""
    V = L*H
    edges = []
    for y in range(H):
        for x in range(L):
            i = y*L + x
            edges.append((i, y*L + (x+1) % L))
            edges.append((i, i+L if y+1 < H else (x-b) % L))
    counts = [0]*(2*V+1)
    for bits in range(1 << V):
        mismatch = sum(((bits >> i) ^ (bits >> j)) & 1 for i, j in edges)
        counts[mismatch] += 1
    assert counts[0] == 2 and sum(counts) == 1 << V
    assert sum(j*c for j, c in enumerate(counts)) == V*(1 << V)
    return counts


def enumerated(K, L, H, b):
    V = L*H
    Z = mp.fsum(c*mp.exp(2*K*(V-j))
                for j, c in enumerate(histogram(L, H, b)) if c)
    return mp.log(Z)/V


def evaluate(precision):
    with mp.workdps(precision):
        K = mp.mpf(7)/20
        s = mp.sinh(2*K)
        A = s + 1/s
        constant = mp.log(2*s)/2

        def gamma(x):
            return mp.acosh(A - mp.cos(x))

        m = gamma(0)
        d = 2*mp.acosh(A/2)
        assert m < d < 2*m < 3*d/2
        P = constant + mp.quad(gamma, [0, mp.pi/2, mp.pi])/(2*mp.pi)

        @lru_cache(None)
        def mode(k, L):
            return gamma(mp.pi*k/L)

        def pressure(L, H, b):
            # x = pi*(2j+a)/L, y = (pi*(2k+c)-b*x)/H. Multiplying over k
            # gives 2(cosh(H gamma(x)) - (-1)^c cos(b*x)) exactly.
            assert b == 0 or 2*b == L
            sectors = {}
            for a in (0, 1):
                factors = [[], []]
                for j in range(L):
                    k = 2*j+a
                    k = min(k, 2*L-k)
                    g = gcd(k, L)
                    ch = mp.cosh(H*mode(k//g, L//g))
                    phase = 1 if b == 0 else (0 if a else (-1)**j)
                    factors[0].append(2*(ch-phase))
                    factors[1].append(2*(ch+phase))
                for c in (0, 1):
                    sectors[a, c] = mp.sqrt(mp.fprod(factors[c]))
            total = mp.fsum((-1 if k == (0, 0) else 1)*v for k, v in sectors.items())
            return constant + mp.log(total/2)/(L*H)

        errors = {}
        direct = []
        for n in SIZES:
            tori = shapes(n)
            p = [pressure(*shape) for shape in tori]
            if n == 3:
                direct = [enumerated(K, *shape) for shape in tori]
                assert max(abs(u-v) for u, v in zip(p, direct)) < mp.power(10, 3-precision)
            square, doubled, F = p
            hat = 2*doubled-square
            errors[n] = tuple(v-P for v in (*p, hat, (F+hat)/2))

        # Independent integral tests. The n-dependent exponential is factored
        # out before integration so the integrals are order n^(-1/2).
        @lru_cache(None)
        def axial(n):
            return mp.exp(-n*m)*mp.quad(lambda x: mp.exp(n*(m-gamma(x))),
                                         [0, mp.pi/2, mp.pi])/mp.pi

        def diagonal(n):
            def integrand(t):
                z = A/(2*abs(mp.cos(t)))
                return mp.exp(n*(d-2*mp.acosh(z)))
            return 2*mp.exp(-n*d)*mp.quad(integrand, [0, mp.pi/2])/mp.pi

        ratios = {}
        for n in CHECKS:
            X, Y, Z = n*axial(n), n*diagonal(n), n*axial(2*n)/2
            sq, _, F, hat, avg = errors[n]
            ratios[n] = (n*n*sq/(2*X), n*n*F/Y, -n*n*hat/Y,
                         n*n*avg/(X*X+2*Z), n*mp.exp(2*m*n)*avg*2*mp.pi/mp.sinh(m))
        for n, (sq, rect, F, hat, avg) in errors.items():
            assert 0 < avg < F < rect < sq and (hat > 0 if n == 3 else hat < 0)
        assert abs(ratios[128][3] - 1) < mp.mpf("2e-9")
        return (K, m, d, P, *direct), errors, ratios


def slope(errors, a, b, i, power=0):
    ratio = abs(errors[a][i]/errors[b][i])
    return (mp.log(ratio) - power*mp.log(mp.mpf(b)/a))/(b-a)


def main():
    mp.dps = PRECISIONS[-1]
    low, high = [evaluate(prec) for prec in PRECISIONS]
    constants, errors, ratios = high
    K, m, d, P, *direct = constants
    pairs = list(zip(low[0], constants))
    for lo, hi in zip(low[1:], high[1:]):
        pairs.extend((u, v) for n in hi for u, v in zip(lo[n], hi[n]))
    mismatch = max(abs(u/v-1) for u, v in pairs)
    assert mismatch < mp.mpf("1e-42")
    print("Zero field square lattice, K =", K)
    print("Decimal precisions", *PRECISIONS)
    print("Maximum relative change in constants, errors and integral ratios < 1e-42")
    print("m =", mp.nstr(m, 35), " d =", mp.nstr(d, 35), " 2m =", mp.nstr(2*m, 35))
    print("P =", mp.nstr(P, 70))
    print("All three spin counts agree with sector products at n=3 within 1e-87.")
    for shape, val in zip(shapes(3), direct):
        print("L,H,b =", shape, "p =", mp.nstr(val, 42))
    print("\nSigned errors relative to P")
    print("n", *LABELS)
    for n, row in errors.items():
        print(n, *(mp.nstr(v, 14, min_fixed=0, max_fixed=0) for v in row))
    print("\nSlopes log(|E(a)/E(b)|)/(b-a)")
    print("a b", *LABELS)
    for a, b in zip(CHECKS, CHECKS[1:]):
        print(a, b, *(mp.nstr(slope(errors, a, b, i), 12) for i in range(5)))
    print("\nSlopes after multiplying E(n) by n^(3/2) for the first four and n for the average")
    print("a b", *LABELS)
    for a, b in zip(CHECKS, CHECKS[1:]):
        print(a, b, *(mp.nstr(slope(errors, a, b, i, power), 12)
                      for i, power in enumerate((1.5, 1.5, 1.5, 1.5, 1))))
    print("\nChecks against Fourier coefficients and leading average amplitude")
    print("n square*n^2/(2X) F*n^2/Y -hat*n^2/Y average*n^2/(X^2+2Z) average*n*exp(2mn)*2pi/sinh(m)")
    for n in CHECKS:
        print(n, *(mp.nstr(v, 16) for v in ratios[n]))


if __name__ == "__main__":
    main()
