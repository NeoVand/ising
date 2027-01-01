"""Critical anisotropic square Ising model, using only Python 3.11+.

K_x = log(3)/2 and K_y = log(2)/2. With t = exp(-2h), a down-spin
set of size j and internal bond counts ex, ey has weight
    (t/36)^j * 9^ex * 4^ey
relative to the all-up configuration. The output is G_j * 36^j.

The finite-lattice diagonal difference and packed polynomial sweep
follow square.py. Rectangles of opposite orientations are computed
separately. The pressure is evaluated independently at zero field.
"""
from decimal import Decimal as D, localcontext
from itertools import combinations
from math import asinh, comb, fsum, log, pi, sin
from pathlib import Path


def sweep(w, end, m, horizontal, vertical):
    """Fixed-up exterior. Entries are polynomials in t/36 through order m."""
    # Each internal edge can be charged to its right or lower endpoint.
    # Thus the weight at degree j is at most 36^j per configuration, even
    # on a partly processed rectangle. No packed coefficient can overflow.
    bits = max(comb(w * end, j) * 36**j for j in range(m + 1)).bit_length()
    mask = (1 << ((m + 1) * bits)) - 1
    digit = (1 << bits) - 1
    size = 1 << w
    state = [0] * size
    state[0] = 1
    for h in range(1, end + 1):
        for i in range(w):
            step = 1 << i
            left = step >> 1
            for start in range(0, size, 2 * step):
                for u in range(start, start + step):
                    # u and u+step differ only at the upper neighbor.
                    v = u + step
                    a, b = state[u], state[v]
                    state[u] = a + b
                    down = a + vertical * b
                    if u & left:
                        down *= horizontal
                    state[v] = (down << bits) & mask
        if h >= w and w + h >= m - 2:
            packed = sum(state)
            yield h, [(packed >> (j * bits)) & digit for j in range(m + 1)]


def log_derivative(q):
    """Coefficients of z Q'(z)/Q(z) for Q(0) = 1."""
    assert q[0] == 1
    f = [0]
    for j in range(1, len(q)):
        f.append(j * q[j] - sum(q[i] * f[j-i] for i in range(1, j)))
    return f


def generate(m):
    # A connected support of order <= m fits a box with w+h <= m+1.
    # Taking third differences along the diagonals counts each translated
    # support once. The minus sign converts the log derivative to moments.
    g = [1] + [0] * m
    for w in range(1, (m + 1) // 2 + 1):
        square = None
        for x, y in ((9, 4), (4, 9)):
            for h, q in sweep(w, m + 1 - w, m, x, y):
                if w == h:
                    if x == 4:
                        assert q == square
                        continue
                    square = q
                shift = m + 1 - w - h
                wt = (-1)**(shift + 1) * comb(3, shift)
                for j, coeff in enumerate(log_derivative(q)):
                    g[j] += wt * coeff
    return g


def torus_check(m=5):
    """Direct subset enumeration on an (m+1)-torus, with no rectangle sweep.

    A connected cluster at order <= m cannot wind around this torus.
    Compute the occupation probability at the origin by formal division.
    """
    L = m + 1
    assert L >= 3
    N = L * L
    top = (1 << L) - 1
    left = sum(1 << (L * i) for i in range(L))
    bits = [1 << i for i in range(N)]
    den = [1] + [0] * m
    num = [0] * (m + 1)
    for j in range(1, m + 1):
        for sites in combinations(bits, j):
            s = sum(sites)
            x = ((s & ~left) >> 1) | ((s & left) << (L - 1))
            y = (s >> L) | ((s & top) << (N - L))
            weight = 9**(s & x).bit_count() * 4**(s & y).bit_count()
            den[j] += weight
            if s & 1:
                num[j] += weight
    g = [1] + [0] * m
    for j in range(1, m + 1):
        g[j] = -num[j] - sum(den[i] * g[j-i] for i in range(1, j))
    return g


def pressure():
    """Specialization of Onsager, Phys. Rev. 65, 117 (1944), Eq. (106).
    https://doi.org/10.1103/PhysRev.65.117

    sinh(2K_x) = 4/3 and a = sinh(2K_y) = 3/4. At criticality the
    dispersion is 2 asinh(a sin(w/2)). The integral of asinh(a sin u)
    from 0 to pi/2 has derivative atan(a)/a and vanishes at zero, so it
    equals Ti2(a). Check against direct Simpson integration below.
    """
    with localcontext() as ctx:
        ctx.prec = 95

        def atan_inv(n):
            return sum(D((-1)**j) / (n**(2*j+1) * (2*j+1)) for j in range(80))

        pi_d = 16 * atan_inv(5) - 4 * atan_inv(239)
        a = D(3) / 4
        # Alternating series. The first neglected term is below 10^-100.
        ti = sum((-1)**j * a**(2*j+1) / (2*j+1)**2 for j in range(400))
        p = (D(8) / 3).ln() / 2 + 2 * ti / pi_d
    n = 4096
    step = pi / (2 * n)
    integral = step / 3 * fsum(
        (1 if i in (0, n) else 4 if i % 2 else 2) * asinh(0.75 * sin(i * step))
        for i in range(n + 1))
    assert abs(float(p) - (log(8/3)/2 + 2*integral/pi)) < 1e-14
    return p


if __name__ == "__main__":
    print(f"Critical anisotropic pressure {pressure():.60f}", flush=True)
    check = torus_check()
    small = generate(8)
    assert check == small[:len(check)]
    print("Direct torus check passed through order 5.", flush=True)
    g = generate(31)
    assert g[:len(small)] == small
    assert all(abs(v) <= 36**j for j, v in enumerate(g))
    out = Path(__file__).resolve().parents[1] / "prl" / "anisotropic-moments.txt"
    out.write_text("".join(f"{j} {v}\n" for j, v in enumerate(g)), encoding="ascii")
    print(f"Wrote orders 0 through {len(g)-1} to {out.name}.")
