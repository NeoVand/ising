"""Exact finite-box checks for the single-phase scale integral. Standard library.

Run python3 critical/phase_check.py.  Each comparison is coefficient by
coefficient in t = tanh(K/m) = b^2/2, including all m parallel copies.
The phase side includes both boundaries of every coordinate direction.
The spin side uses a separate representation by square layers with free edges.

For n < x < n+1 put q=x+1. All edge anchors are in [0,n]^3. The smallest
possible positive gap in z1+q*z2+q^2*z3 is bounded below by
min(1,q-n,q^2-n*(q+1)) >= 1 by comparing highest differing digits.
The 3m copy labels per anchor therefore give log-base-4 gaps >= 1.
A nonzero signed frequency sum with coefficients in {-2,...,2} has
magnitude >= largest*(1-2/3) >= 4/3. Hence the Fourier transform
(1-|frequency|)_+ of sinc^2(tau/2)/(2*pi) projects to exact zero at
each label separately. No floating-point trigonometric quadrature is used.

The scale test compares exact weights of each log integral A_n as a
formal variable. It uses A_1=0 verified by the finite-box computations.
For the infinite identity, A_floor(x)/x^3 -> c gives
integral_R^(2R) A_floor(u) u^(-4) du -> c log(2).
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb


def frequencies(x, m):
    n, q = int(x), x + 1
    assert n < x < n + 1 and m >= 1
    labels = {}
    for i, z in enumerate(product(range(1, n + 1), repeat=3)):
        for d, step, j in product(range(3), (0, -1), range(m)):
            anchor = list(z)
            anchor[d] += step
            key = tuple(anchor), d, j
            labels.setdefault(key, []).append(i)

    def exponent(key):
        (a, b, c), d, j = key
        return 1 + 3*m*(a + q*b + q*q*c) + m*d + j

    ordered = sorted(labels, key=exponent)
    powers = [exponent(k) for k in ordered]
    assert powers[0] >= 1
    assert all(b - a >= 1 for a, b in zip(powers, powers[1:]))
    ends = [labels[k] for k in ordered]
    assert Counter(map(len, ends)) == Counter({1: 6*m*n*n, 2: 3*m*n*n*(n-1)})
    return ends


def modes(endpoints):
    """Project one frequency, keeping site-sign parity and the power of t."""
    weights = Counter()
    for signs in product((-1, 0, 1), repeat=len(endpoints)):
        if sum(signs):
            continue
        active = [i for i, k in zip(endpoints, signs) if k]
        # Each selected endpoint contributes (b/2)*sigma, and b^2/4=t/2.
        degree = len(active)//2
        weights[sum(1 << i for i in active), degree] += F(1, 2**degree)
    assert all(w.denominator == 1 for w in weights.values())
    return [(mask, j, int(w)) for (mask, j), w in weights.items()]


def phase(x, m):
    ends = frequencies(x, m)
    # After the final use of a site only even sign parity survives.
    last = {site: i for i, pair in enumerate(ends) for site in pair}
    polynomials = {0: [1]}
    degree = 0
    for i, pair in enumerate(ends):
        project = sum(1 << site for site in pair if last[site] == i)
        updates = modes(pair)
        degree += max(k for _, k, _ in updates)
        new = {}
        for mask, coefficients in polynomials.items():
            for flip, shift, weight in updates:
                dst = mask ^ flip
                if dst & project:
                    continue
                if dst not in new:
                    new[dst] = [0]*(degree + 1)
                row = new[dst]
                for j, coefficient in enumerate(coefficients):
                    row[j + shift] += weight*coefficient
        polynomials = new
    assert list(polynomials) == [0]
    return polynomials[0]


def spin_histogram(n):
    """Enumerate spins by their disagreement count. For n=3 fix the central
    plane and sum the two independent outer planes by histogram convolution.
    """
    states = range(1 << (n*n))
    links = [(i, i+1) for i in range(n*n) if (i+1) % n]
    links += [(i, i+n) for i in range(n*(n-1))]
    defects = [sum(((s >> i) ^ (s >> j)) & 1 for i,j in links) for s in states]
    if n == 1:
        return Counter(defects)
    assert n in (2, 3)
    histogram = Counter()
    for middle in states:
        outer = Counter(defects[s] + (s ^ middle).bit_count() for s in states)
        for a, count in outer.items():
            if n == 2:
                histogram[defects[middle] + a] += count
            else:
                for b, multiplicity in outer.items():
                    histogram[defects[middle] + a + b] += count*multiplicity
    assert sum(histogram.values()) == 2**(n**3)
    return histogram


def spin(n, m, histogram):
    """Return the exact polynomial 2^-N sum_sigma product_e(1+t sigma_i sigma_j)^m."""
    degree = 3*m*n*n*(n-1)
    coefficients = [0]*(degree + 1)
    for disagreements, count in histogram.items():
        minus = m*disagreements
        plus = degree - minus
        for i in range(minus+1):
            factor = (-1)**i*comb(minus,i)*count
            for j in range(plus+1):
                coefficients[i+j] += factor*comb(plus,j)
    return [F(c, 2**(n**3)) for c in coefficients]


def weights(start, stop, scale):
    """Coefficients of A_n in integral A_floor(scale*x) x^-4/scale^3 dx."""
    result = Counter()
    a = start
    while a < stop:
        n = int(scale*a)
        b = min(stop, F(n+1, scale))
        result[n] += (a**-3 - b**-3)/(3*scale**3)
        a = b
    return result


def scale_test(R):
    lhs = weights(F(1), R, 2)
    lhs.subtract(weights(F(1), R, 1))
    rhs = weights(R, 2*R, 1)
    lhs.subtract(rhs)
    assert lhs[1] == -F(7,24)
    assert all(value == 0 for key, value in lhs.items() if key > 1)


def main():
    if not __debug__:
        raise ValueError("Keep assertions enabled")
    print("Coefficients in t = tanh(K/m). All comparisons are exact.")
    print("n m  checked  nonzero  top_degree  value_at_t=2/9")
    for n in (1, 2, 3):
        histogram = spin_histogram(n)
        for m in (1, 2, 3):
            expected = spin(n, m, histogram)
            # Check the actual label gaps close to both cell boundaries too.
            for fraction in (F(1, 10**6), F(999999, 10**6)):
                frequencies(n + fraction, m)
            actual = phase(n + F(1, 2), m)
            assert expected == actual
            assert actual[0] == 1 and min(actual) >= 0
            if n == 1:
                assert actual == [1]
            degree = max(i for i, v in enumerate(actual) if v)
            value = sum(v*F(2,9)**i for i,v in enumerate(actual))
            print(n, m, len(actual), sum(v != 0 for v in actual), degree,
                  value if n <= 2 else f"{float(value):.12g} (rounded)")
            if n == 2 and m <= 2:
                print("  coefficients from degree 0:", *actual)
    for j in range(8, 801):
        scale_test(F(j,8))
    print("Scale boundary identity passed for R = j/8, 8 <= j <= 800.")
    print("All 9 polynomial comparisons and all 793 exact scale checks passed.")


if __name__ == "__main__":
    main()
