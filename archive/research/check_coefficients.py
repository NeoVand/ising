"""Check the 34 polynomial rows of arXiv:2612.31314v1 using only Python's stdlib.

Run with python3 research/check_coefficients.py. Integer and rational arithmetic
is used for all series comparisons. Only the last two evaluations use decimals.
"""

import csv
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "references/ising-lean/data/b_nk_n1_to_34.csv"
ORDER = 34

# Arisue & Fujiwara, https://arxiv.org/pdf/hep-lat/0209002#page=3, Table I.
# [v^(2i)] (pressure - log 2 - 3 log cosh K), i = 1,...,17, v = tanh K.
HIGH_T = (
    "0", "3", "22", "375/2", "1980", "24044", "319170", "18059031/4",
    "201010408/3", "5162283633/5", "16397040750", "266958797382",
    "4437596650548", "525549581866326/7", "6448284363491202/5",
    "179577198475709847/8", "395251648062268272",
)
# Bhanot, Creutz & Lacki, https://arxiv.org/pdf/hep-lat/9206020#page=9,
# Table I. Their u = exp(-2K), so e_(2s) multiplies y^s with y = u^2.
ENERGY = (
    0, 0, 0, 12, 0, 60, -84, 420, -1056, 3756, -11220, 37356,
    -118164, 389220, -1261932, 4163592, -13680288, 45339000, -150244860,
    500333916, -1668189060, 5579763432, -18692075820, 62762602860, -211062133044,
)
# Vohwinkel, https://arxiv.org/pdf/hep-lat/9211052#page=6, Table 2, u = y.
MAGNETIZATION = (
    1, 0, 0, -2, 0, -12, 14, -90, 192, -792, 2148, -7716, 23262,
    -79512, 252054, -846628, 2753520, -9205800, 30371124, -101585544,
    338095596, -1133491188, 3794908752, -12758932158, 42903505030,
    -144655483440, 488092130664, -1650000819068, 5583090702798,
    -18918470423736, 64167341172984, -217893807812346, 740578734923544,
)


def check(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: got {actual}, expected {expected}")


def read_rows(path):
    rows = {n: [] for n in range(1, ORDER + 1)}
    with path.open(newline="", encoding="utf-8") as source:
        reader = csv.reader(source)
        check("columns", next(reader), ["n", "k", "b_nk"])
        for line in reader:
            n, k, value = map(int, line)
            check(f"row {n} index", k, len(rows[n]))
            rows[n].append(value)
    for n, row in rows.items():
        check(f"row {n} length", len(row), 2*n + 1)
        check(f"row {n} constant", 2*row[0], comb(2*n, n))  # Appendix C.2
    return rows


def high_temperature(rows):
    # Eq. (5.22) after removing the independent spin and bond factors.
    # 3K - 3 log cosh K = 3 log(1+v). Each (n,k) term subtracts
    # b_nk/n * v^n (1-v)^(2k) / (1+v)^(2n+2k), so n > ORDER cannot enter.
    series = {r: Fraction(3*(-1)**(r+1), r) for r in range(1, ORDER + 1)}
    for n, row in rows.items():
        for k, b in enumerate(row):
            for j in range(ORDER - n + 1):
                coeff = (-1)**j * sum(
                    comb(2*k, i) * comb(2*n + 2*k + j - i - 1, j - i)
                    for i in range(min(j, 2*k) + 1)
                )
                series[n+j] -= Fraction(b*coeff, n)
    for r, value in series.items():
        expected = 0 if r % 2 else Fraction(HIGH_T[r//2 - 1])
        check(f"pressure v^{r}", value, expected)


def low_temperature(rows):
    # Invert the triangular moment transform (1.5) for G_n(y).
    newton = {}
    for n, row in rows.items():
        poly = [0] * (3*n + 1)
        for k, b in enumerate(row):
            for j in range(n + 1):
                poly[k+j] += (-1)**j * comb(n, j) * b
        poly[0] -= comb(2*n, n) // 2
        for m, prior in newton.items():
            weight = comb(2*n, n+m)
            for s, coeff in enumerate(prior):
                poly[s] -= weight * coeff
        for s, coeff in enumerate(poly):
            if s**3 < 27*n**2:  # Appendix C.2, Lemma G.1
                check(f"G_{n} support at y^{s}", coeff, 0)
        newton[n] = poly

    # Eq. (C.6) with fugacity t retained: p - 3K - h = -sum G_m t^m/m.
    # Apply -d/dK or d/dh and then set t = 1 on the low-temperature branch.
    for s, expected in enumerate(MAGNETIZATION):
        if s**3 >= 27*(ORDER + 1)**2:
            raise ValueError(f"insufficient rows for y^{s}")
        terms = [(m, g[s]) for m, g in newton.items() if s < len(g)]
        mag = int(s == 0) + 2 * sum(c for _, c in terms)
        check(f"magnetization y^{s}", mag, expected)
        if s < len(ENERGY):
            energy = -4*s * sum(Fraction(c, m) for m, c in terms)
            check(f"energy above ground y^{s}", energy, ENERGY[s])


def pressure(rows, K, h):
    # Theorem 6.1. Round only for display. This is not interval arithmetic.
    with localcontext() as ctx:
        ctx.prec = 60
        y = (-4*K).exp()
        two_cosh = h.exp() + (-h).exp()
        w = 4 / two_cosh**2
        xi = (1-y)*w/4
        p = two_cosh.ln() + 3*K
        for n, row in rows.items():
            pal = Decimal(0)
            for b in reversed(row):
                pal = pal*y + b
            p -= pal * xi**n / n
        return p, w**(ORDER+1) / Decimal(ORDER).sqrt()


if __name__ == "__main__":
    rows = read_rows(DATA)
    print(f"Passed structure and constant terms for {len(rows)} rows, "
          f"{sum(map(len, rows.values()))} integers.")
    high_temperature(rows)
    print("Passed high-T pressure through v^34 (17 tabulated even orders and 17 odd zeros).")
    low_temperature(rows)
    print("Passed low-T energy through y^24 and spontaneous magnetization through y^32.")
    print("These series checks do not prove the formula or determine each CSV entry.")
    for h in [Decimal(0), Decimal("0.5")]:
        K = Decimal("0.221654626")
        p, error = pressure(rows, K, h)
        print(f"K={K}, h={h}: p_34={p:.16f}, truncation bound={error:.12g}, "
              f"lower endpoint={p-error:.16f} (rounded)")
