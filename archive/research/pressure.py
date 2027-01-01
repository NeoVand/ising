"""Checks for the pressure note. Python 3.9+, standard library only.

Run python3 research/pressure.py. Published coefficients are input data.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, floor, ceil
from check_coefficients import read_rows, DATA


def moments(rows, y):
    """Inverse of Li et al. (1.5), using integers, fractions or guard digits."""
    g = [1]
    for n, row in rows.items():
        poly = 0
        for c in reversed(row):
            poly = y * poly + c
        g.append((1-y)**n * poly - comb(2*n,n)//2
                 - sum(comb(2*n,n+j)*g[j] for j in range(1,n)))
    return g


def fejer(g):
    d = [0, 1]
    for a in g[1:]:
        d.append(2*d[-1]-d[-2]+2*a)
    return d


def susceptibility(d, n):
    return F(4,n*n)*sum((n-j)*d[j] for j in range(1,n))


def dyadic_increment(g, n):
    """Integral of F_n^2 computed independently via Fourier convolution."""
    return sum(F((n-abs(i))*(n-abs(j)),n*n)*g[abs(i+j)]
               for i in range(1-n,n) for j in range(1-n,n))


def rooted(n, y):
    """Rooted ratio on the l1 ball. Truncate numerator and denominator."""
    ball = [(0,0,0)] + [u for u in product(range(1-n,n), repeat=3)
                        if 0 < sum(map(abs,u)) < n]
    neighbours = {u: {v for v in ball if sum(abs(a-b) for a,b in zip(u,v)) == 1}
                  for u in ball}
    powers = [F(1)] + [y**k for k in range(1,3*n+1)]
    den, g = [1], [1]
    for k in range(1,n+1):
        # At size n only the numerator is needed.
        subsets = combinations(ball[1:],k-1) if k == n else combinations(ball,k)
        total, with_origin = 0, 0
        for sub in subsets:
            S = (ball[0],) + sub if k == n else sub
            e = sum(b in neighbours[a] for a,b in combinations(S,2))
            w = powers[3*k-e]
            total += w
            if S[0] == ball[0]:
                with_origin += w
        if k < n:
            den.append(total)
        g.append(-with_origin-sum(den[i]*g[k-i] for i in range(1,k)))
    return g


def integrated_weights(n, r, terms):
    """Integrate (x^(j-1)-x^(2n-j-1))/(1+x^n)^2 and bound the omitted tail.

    Expand (1+x^n)^-2 = sum (k+1) 2^(-k-2) (1-x^n)^k. For rational r this
    uses exact arithmetic. For Decimal r, the bound omits rounding error.
    """
    def primitive(j):
        factor = r**j
        value = factor / j
        result = value / 4
        for k in range(1,terms):
            factor *= 1-rn
            value = (factor + k*n*value) / (j+k*n)
            result += (k+1)*value / 2**(k+2)
        return result
    rn = r**n
    weights = [0] + [primitive(j)-primitive(2*n-j) for j in range(1,n)]
    error = sum(r**j/j for j in range(1,n)) * (terms+2) / 2**(terms+1)
    return weights, error


def log_one_plus(r, terms=50):
    """Rational enclosure of log(1+r), 0 <= r <= 1."""
    assert 0 <= r <= 1
    u = F(r)/(2+r)
    lo = 2*sum(u**(2*k+1)/(2*k+1) for k in range(terms))
    return lo, lo+2*u**(2*terms+1)/((2*terms+1)*(1-u*u))


def rational_certificate(g, n, r, terms=95):
    """Outward enclosure of p - 3K - |h|, given exact moments and rational r."""
    assert all(abs(a) <= 1 and isinstance(a, (int,F)) for a in g[:n])
    assert 0 < r <= 1 and 1 <= n <= len(g)
    w, err = integrated_weights(n, F(r), terms)
    c = sum(w[j]*g[j] for j in range(1,n))
    a,b = log_one_plus(F(r)**n)
    width = 2*F(r)**n/(n*(1+F(r)**n))
    return a/n-c-err-width, b/n-c+err


def pressure(g, K, h, n):
    """Decimal evaluation of the geometric bound, without directed rounding."""
    r = (-2*abs(h)).exp()
    w, tail = integrated_weights(n, r, 225)
    assert tail < D("1e-60")
    U = 3*K+abs(h)+(1+r**n).ln()/n-sum(w[j]*g[j] for j in range(1,n))
    width = 2*r**n/(n*(1+r**n))
    return U-width, U, width


def estimates(g,r):
    """Return P_n, W_n and T_n above the aligned term. Use Fraction or Decimal."""
    d = fejer(g)
    n = len(g)
    P = sum((j-d[j])*(r**(j-1)/(j-1)-2*r**j/j+r**(j+1)/(j+1))/2
            for j in range(2,n+1))
    one = r**0
    tail = r**n/2*((n+1)*one/n-n*r/(n+1))
    return P, P+tail, P+tail*(1-d[n]*one/n)


def finite_test():
    """Enumerate all configurations on an open cube of eight spins."""
    sites = list(product(range(2),repeat=3))
    edges = [(i,j) for i,j in combinations(range(8),2)
             if sum(a!=b for a,b in zip(sites[i],sites[j])) == 1]
    count = 0
    for v in [F(1), F(3,4), F(1,3), F(1,50)]:
        # v=e^(-2K). Here the aligned term is K*|E|/8 + |h|.
        q = [0]*9
        for config in product(range(2),repeat=8):
            q[sum(config)] += v**sum(config[i]!=config[j] for i,j in edges)
        g = [1]
        for j in range(1,13):
            g.append(-F(j,8)*(q[j] if j<=8 else 0)
                     -sum(q[i]*g[j-i] for i in range(1,min(8,j-1)+1)))
        d = fejer(g)
        for r in [F(1), F(7,8), F(1,2)]:
            val = sum(c*r**i for i,c in enumerate(q))
            # Scale to [1,2) before using the series for the logarithm.
            k = 0
            while val >= 2:
                val /= 2
                k += 1
            x = log_one_plus(val-1)
            t = log_one_plus(1)
            lo, hi = [(u+k*w)/8 for u,w in zip(x,t)]
            for n in [2,3,6,13]:
                lower, upper = rational_certificate(g,n,r,50)
                assert lower <= lo <= hi <= upper
                P,W,T = estimates(g[:n],r)
                assert 2*P-W <= lo <= hi <= W
                assert 2*P-W <= T <= W
                if r == 1:
                    assert W == F(3,4)-sum(F(d[m],(m-1)*m*(m+1)) for m in range(2,n+1))
                # Cross-check X_n against the exact magnetization at h_n.
                z = F(n-1,n+1)
                M = 1-sum(j*c*z**j for j,c in enumerate(q))/(4*sum(c*z**j for j,c in enumerate(q)))
                X = susceptibility(d,n)
                assert F(1,9)*n*M <= X <= F(4,3)*n*M
                count += 1
    return count


def main():
    rows = read_rows(DATA)
    for y in [F(1), F(1,3), F(2,5), F(1,2)]:
        g = moments(rows,y)
        assert rooted(4,y) == g[:5]
        d = fejer(g)
        assert all(0 <= a <= 2*j for j,a in enumerate(d))
        for n in (1,2,4,8,16):
            jump = susceptibility(d,2*n)-susceptibility(d,n)
            assert jump == dyadic_increment(g,n) >= 0
    print("Exact checks passed for the local formula through degree 4 at four couplings")
    print("and 20 dyadic susceptibility identities using the published table.")
    print(f"Both pressure bounds enclosed all {finite_test()} finite-cube tests.")
    # y=1/2 => 3K=3 log(2)/4, r=1 => h=0.
    g = moments(rows,F(1,2))
    a,b = log_one_plus(1)
    for n in (5,35):
        lo,hi = rational_certificate(g,n,F(1))
        lo += 3*a/4
        hi += 3*b/4
        scale = 10**18
        print(f"y=1/2 h=0 n={n}, outward endpoints in units of 1e-18:",
              floor(lo*scale), ceil(hi*scale))
    with localcontext() as ctx:
        ctx.prec = 100
        K = D("0.221654626")
        g = moments(rows,(-4*K).exp())
        print("K=0.221654626, 34 rows. Rounded decimals, no directed rounding.")
        for h in [D("0"),D("0.05"),D("0.1"),D("0.5")]:
            lo,hi,width = pressure(g,K,h,35)
            old = (2/(h.exp()+(-h).exp()))**70 / D(34).sqrt()
            print(f"h={h!s:<4}  [{lo:.22f}, {hi:.22f}]  width={width:.6g}  old={old:.6g}")
        for kval in ("0.1","0.221654626","0.3"):
            g = moments(rows,(-4*D(kval)).exp())
            d = fejer(g)
            print("K="+kval+"  n, D_n/n, X_n, W_n, T_n at h=0")
            for n in (4,8,16,32):
                X = 4*sum((n-j)*d[j] for j in range(1,n))/n**2
                _,W,T = estimates(g[:n],D(1))
                print(f"  {n:2}  {d[n]/n:.8f}  {X:.8f}  {3*D(kval)+W:.10f}  {3*D(kval)+T:.10f}")
        for h in (D(0),D("0.3")):
            for n in (2,5,12,35):
                lo,hi,_ = pressure([(-1)**j for j in range(n)],D(0),h,n)
                exact = (h.exp()+(-h).exp()).ln()
                assert lo-D("1e-57") <= exact <= hi+D("1e-57")
                lo,hi,_ = pressure([1]+[0]*(n-1),D(0),h,n)
                assert lo <= h <= hi
        print("Independent-spin and locked-spin limits passed.")


if __name__ == "__main__":
    main()
