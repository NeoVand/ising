"""Equal-input tests for the pressure estimators. Run python3 research/baselines.py.

Uses only Python's standard library and the stored moment tables. See baselines.md
for definitions and limitations. All pressures are reduced pressures per site.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import comb

from check_coefficients import HIGH_T
from compare import (DATA, OUT, anisotropic_p, chain_g, estimates, fejer,
                     isotropic_p, moments, read_rows)

KC = D("0.221654626")
ORDERED = D("0.30")
ZERO, ONE = D(0), D(1)


def identity_check(limit=35):
    """Exact linear-form test on all basis vectors, including the constant."""
    for j in range(limit):
        g = [F(k == j) for k in range(limit)]
        # D_n has constant n times G_0. Generalize fejer() to variable G_0.
        d = [F(0), g[0]]
        for a in g[1:]:
            d.append(2*d[-1] - d[-2] + 2*a)
        w, p = 3*g[0]/4, F(0)
        for n in range(2, limit+1):
            w -= d[n]/((n-1)*n*(n+1))
            p -= g[n-1]/(n-1)
            assert d[n]-d[n-1] == g[0]+2*sum(g[1:n])
            assert w-p == (d[n]-d[n-1])/(2*n) + d[n]/(2*n*(n+1))
            t = w-d[n]/n * (F(1, 2*n)+F(1, 2*(n+1)))
            assert t-p == sum(k*g[k] for k in range(1, n))/n**2


def solve(a):
    """Solve augmented system by Gauss-Jordan elimination with pivoting."""
    for i in range(len(a)):
        k = max(range(i, len(a)), key=lambda k: abs(a[k][i]))
        a[k], a[i] = a[i], a[k]
        if not a[i][i]:
            raise ValueError("singular Padé system")
        a[i] = [v/a[i][i] for v in a[i]]
        for k in range(len(a)):
            if i != k:
                a[k] = [v-a[k][i]*w for v, w in zip(a[k], a[i])]
    return [row[-1] for row in a]


def pade(c, m):
    """[L/M] of c[0]+c[1]t+... at t=1, L+M=len(c)-1. Return value & test."""
    l = len(c)-1-m
    a = [[c[i-j] if j <= i else ZERO for j in range(1, m+1)]+[-c[i]]
         for i in range(l+1, len(c))]
    q = [ONE] + solve(a)
    product = [sum(q[j]*c[i-j] for j in range(min(m, i)+1))
               for i in range(len(c))]
    assert all(abs(v) < D("1e-85") for v in product[l+1:])
    # A strictly positive minimum Bernstein coefficient suffices for Q>0 on
    # [0,1]. Failing this sufficient test does not establish a pole.
    lower = min(sum(q[j]*comb(k, j)/comb(m, j) for j in range(k+1))
                for k in range(m+1))
    return (sum(product[:l+1])/sum(q) if lower > 0 else None), lower


def ratio_tail(c):
    """Extrapolate u_{k+1}/u_k=(k+a)/(k+b) from two successive ratios.

    Here c[k]=u_k for k>=1. For i=len(c)-1 the omitted tail is modeled
    by u_i (i+a)/(b-a-1). Only use positive, decreasing, summable fits.
    """
    i = len(c)-1
    if i < 3 or not c[-3] > c[-2] > c[-1] > 0:
        return None
    r1, r2 = c[-2]/c[-3], c[-1]/c[-2]
    if r2 <= r1:
        return None
    b = (1-r2)/(r2-r1)-i+2
    a = r2*(i-1+b)-(i-1)
    if b-a <= 1 or i-2+a <= 0:
        return None
    return c[-1]*(i+a)/(b-a-1)


def number(x):
    return "nan" if x is None else f"{x:.15e}"


def comparison(g, c, truth):
    """Use exactly n-1 nonconstant fugacity moments in every row."""
    if truth is None:
        header = "n W T A P Pade Ratio PadeAlt"
    else:
        header = "n Werr Terr Aerr Perr PadeErr RatioErr PadeAltErr"
    lines = [header+" minBern minBernAlt magPartial rawGap"]
    d = fejer(g)
    for n, w, t, _, fit, _, _ in estimates(g, c):
        coeff = [c]+[-g[j]/j for j in range(1, n)]
        p = sum(coeff)
        pd, lower = pade(coeff, n//2)
        alt, lower2 = pade(coeff, (n-1)//2)
        extra = ratio_tail(coeff)
        ratio = None if extra is None else p + extra
        mag = ONE+2*sum(g[1:n])
        gap = mag/(2*n)+d[n]/(2*n*(n+1))
        assert abs(w-p-gap) < D("1e-85")
        assert abs(t-p-sum(k*g[k] for k in range(1, n))/n**2) < D("1e-85")
        vals = [w, t, fit, p, pd, ratio, alt]
        if truth is not None:
            vals = [None if v is None else abs(v-truth) for v in vals]
        lines.append(" ".join([str(n)]+[number(v) for v in
                     vals+[lower, lower2, mag, gap]]))
    return lines


def high_t():
    """Separate critical estimate from the published high-temperature series."""
    lines = ["m HTsum Ratio"]
    v = ((2*KC).exp()-1)/((2*KC).exp()+1)
    terms = [D(2).ln()+3*((KC.exp()+(-KC).exp())/2).ln()]
    for m, coeff in enumerate(map(F, HIGH_T), 1):
        terms.append(v**(2*m)*coeff.numerator/coeff.denominator)
        partial = sum(terms)
        tail = ratio_tail(terms)
        lines.append(f"{m} {number(partial)} {number(None if tail is None else partial+tail)}")
    return lines


def compute(prec):
    with localcontext() as ctx:
        ctx.prec = prec
        def read(which):
            path = OUT/(which+"-moments.txt")
            for i, line in enumerate(path.read_text(encoding="ascii").splitlines()):
                j, *z = map(int, line.split())
                assert j == i
                yield j, *z

        rt = D(2).sqrt()
        g1 = [D(a)-rt*b for _, a, b in read("square")]
        g2 = [D(a)/D(36)**j for j, a in read("anisotropic")]
        assert len(g1) == len(g2) == 32 and g1[0] == g2[0] == 1
        d1, d2 = fejer(g1), fejer(g2)
        discrepancy = max(abs(b/a-1) for a, b in zip(d1[1:], d2[1:]))
        results = {
            "isotropic": comparison(g1, (1+rt).ln(), isotropic_p()),
            "anisotropic": comparison(g2, D(6).ln()/2, anisotropic_p()),
            "highT": high_t(),
        }
        for k in map(D, ("0.3", "1.5", "2.5")):
            results["chain"+str(k)] = comparison(chain_g(k, 31), k, (k.exp()+(-k).exp()).ln())
        rows = read_rows(DATA)
        for name, k in (("cubic", KC), ("ordered", ORDERED)):
            g = moments(rows, (-4*k).exp())
            assert len(g) == 35 and g[0] == 1
            results[name] = comparison(g, 3*k, None)
        return results, number(discrepancy)


def main():
    if not __debug__:
        raise RuntimeError("Run without Python's -O flag.")
    identity_check()
    print("Exact coefficientwise W-P, T-P and magnetization identities passed through n=35.")
    results, difference = compute(220)
    assert (results, difference) == compute(300), "unstable displayed digits"
    print("All displayed columns agree at 220 and 300 decimal digits.")
    print("Max |D_anisotropic/D_isotropic - 1|, orders 1 to 32:", difference)
    for name, lines in results.items():
        (OUT/("baselines-"+name+".dat")).write_text("\n".join(lines)+"\n", encoding="ascii")
        print(name, lines[0], lines[-1], sep="\n")


if __name__ == "__main__":
    main()
