"""Exact arithmetic checks for the sharp zero-field pressure interval.

This verifies the scalar polynomial and numerical comparisons used to prove
positivity of the Fourier transform. The analytic identities, GHS inequality,
and passage to the periodic kernel are separate arguments in the paper.
Run with Python 3 without optimization. Only the standard library is needed.
"""

from fractions import Fraction as F
from math import comb


Z = F(7, 4)
C = F(17, 10)
B = Z**2


def correction(y):
    """The half-transform of C |s|^3 exp(-Z |s|), at y = x^2."""
    return 6 * C * (y**2 - 6 * B * y + B**2) / (y + B) ** 4


def polynomial():
    """Coefficients of (1/2 - y/20)(y+B)^4 + 6C(y^2 - 6By + B^2)."""
    coeff = [F(0)] * 6
    for j in range(5):
        term = comb(4, j) * B ** (4 - j)
        coeff[j] += term / 2
        coeff[j + 1] -= term / 20
    coeff[0] += 6 * C * B**2
    coeff[1] -= 36 * C * B
    coeff[2] += 6 * C
    return coeff


def transformed(coeff, a, b):
    """Expand (1+w)^d Q((a+bw)/(1+w)) in ascending powers of w."""
    d = len(coeff) - 1
    out = [F(0)] * (d + 1)
    for j, value in enumerate(coeff):
        for k in range(j + 1):
            for l in range(d - j + 1):
                out[k + l] += (value * comb(j, k) * a ** (j - k) *
                               b**k * comb(d - j, l))
    return out


def verify():
    if not __debug__:
        raise RuntimeError("Rerun without -O to enable the arithmetic checks")

    # ln 2 = 2 atanh(1/3). Bound the tail by a geometric series.
    q = F(1, 3)
    lower = 2 * (q + q**3 / 3 + q**5 / 5)
    upper = lower + 2 * q**7 / (7 * (1 - q**2))
    assert F(69, 100) < lower < upper < F(347, 500)

    # 0 <= x <= 3. Positive coefficients give positivity also at both ends.
    coeff = polynomial()
    for a, b in [(0, 2), (2, 9)]:
        row = transformed(coeff, a, b)
        assert all(v > 24 for v in row)
        print(f"y in [{a}, {b}]  " + " ".join(map(str, row)))

    # 3 <= x <= 17/4. Use 3.14 < pi < 22/7 and cos v >= 1 - v^2/2.
    left, middle, right = F(3), F(17, 4), F(11, 2)
    pi_lo, pi_hi = F(314, 100), F(22, 7)
    dist = max(middle - pi_lo, pi_hi - left)
    assert 1 - dist**2 / 2 >= F(3, 8)
    mass = F(138, 100)
    assert 2 * lower > mass and 12*(1-F(2,16)+F(3,81)) / mass < 8
    minimum = (1 + F(3, 8) - 2 / left) * mass / (middle**2 + 8)
    assert minimum > F(37, 1000) > -correction(left**2)
    # Derivative sign from a concave quadratic, checked at the endpoints.
    for y in [left**2, middle**2]:
        assert -y**2 + 10 * B * y - 5 * B**2 > 0

    # 17/4 <= x <= 11/2. Both terms are nonnegative.
    assert middle > pi_hi and right < 2 * pi_lo
    for x in [middle, right]:
        assert x * (2 * pi_lo - x) > 4
    assert middle**2 > 3 * B and correction(middle**2) > 0

    # x >= 11/2. x^4 D(x) increases, by differentiating in u = B/x^2.
    u = B / right**2
    assert 10 * u < 5
    assert right**4 * correction(right**2) > F(279, 100) > 4 * upper
    print("All rational kernel checks passed.")


if __name__ == "__main__":
    verify()
