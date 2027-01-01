"""Exact finite-jet tests for the isotropic simple-cubic pressure at zero field.

Run python3 research/dream/series_search.py. Uses only the standard library.
The algebraic exclusions are conditional on the exact series data, cited in
series_search.md. No numerical estimates of the critical point enter.
"""
import sys
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_coefficients import ENERGY, HIGH_T, DATA, high_temperature, low_temperature, read_rows

# Arisue and Fujiwara, Table I, https://arxiv.org/pdf/hep-lat/0209002#page=3
# These six orders do not overlap the 34-row independent check.
HOT = [F(0)] + list(map(F, HIGH_T + (
    "21093662188820520521/3", "126225408651399082182",
    "4569217533196761997785/2", "291591287110968623857940/7",
    "8410722262379235048686604/11", "14120314204713719766888210")))
# Bhanot, Creutz and Lacki, Table I, https://arxiv.org/pdf/hep-lat/9206020#page=9
COLD = [F(0)] + [F(c,4*j) for j,c in enumerate(ENERGY) if j]
# Bhanot et al., Table V, https://arxiv.org/pdf/hep-lat/9303002#page=19
COLD.extend(F(c,4*j) for j,c in enumerate(
    (711052107060, -2398859016684, 8104930537260), start=25))
P = 1_000_003


def extend_cold(rows):
    """Triangular inversion of the 34 rows, through the guaranteed y^32."""
    for j in range(1,33):
        assert j**3 < 27*(len(rows)+1)**2
        g = {}
        for n,b in rows.items():
            if j**3 < 27*n**2:
                break
            g[n] = sum((-1)**i*comb(n,i)*b[j-i]
                       for i in range(max(0,j-len(b)+1),min(n,j)+1))
            g[n] -= sum(comb(2*n,n+m)*c for m,c in g.items() if m<n)
        bj = -sum((F(c,m) for m,c in g.items()),F(0))
        if j<len(COLD):
            assert bj==COLD[j]
        else:
            COLD.append(bj)
            print('34-row prediction',j,'energy coefficient',4*j*bj)


def residue(a):
    return a.numerator * pow(a.denominator, -1, P) % P


def det_rank(matrix):
    """Return determinant mod P (or zero if not square) and column rank."""
    a = [row.copy() for row in matrix]
    m, n = len(a), len(a[0])
    i, determinant = 0, 1
    for j in range(n):
        k = next((k for k in range(i,m) if a[k][j]),None)
        if k is None: continue
        if i != k:
            a[i], a[k] = a[k], a[i]
            determinant = -determinant
        determinant = determinant * a[i][j] % P
        u = pow(a[i][j], -1, P)
        for k in range(i+1,m):
            c = a[k][j]*u % P
            if c:
                for l in range(j,n):
                    a[k][l] = (a[k][l]-c*a[i][l]) % P
        i += 1
    return determinant if i == m == n else 0, i


def trim(f):
    while f and f[-1] == 0: f.pop()
    return f


def gcd(f,g):
    f,g = f.copy(),g.copy()
    while g:
        while len(f) >= len(g):
            c = f[-1]*pow(g[-1], -1, P) % P
            for j in range(1,len(g)+1):
                f[-j] = (f[-j]-c*g[-j]) % P
            trim(f)
        f,g = g,f
    return f


def interpolate(values):
    """Newton interpolation at consecutive residues starting from zero."""
    z = [0]*len(values)
    f, factorial = [1],1
    for j in range(len(values)):
        c = values[0]*pow(factorial,-1,P) % P
        for i,t in enumerate(f): z[i] = (z[i]+c*t)%P
        values = [(b-a)%P for a,b in zip(values,values[1:])]
        f = [(a-j*b)%P for a,b in zip([0]+f,f+[0])]
        factorial = factorial*(j+1)%P
    return trim(z)


def theta(f, n):
    """D=x d/dx. z=x(1-z)^2/4. Return [x^i]D(f(z)-3/2 log(1-z))."""
    return [sum(((F(3,2)+j*f[j])*(-1)**(i-j)*comb(2*i,i-j)
                 for j in range(1,i+1)), F(0)) / 4**i for i in range(n+1)]


def theta_w(f, n):
    """D=w d/dw, w=exp(2K)-1. Hot series at w=0 or regular cold part at 1/w=0."""
    q = [F(0)]
    for i in range(1,n+1):
        s = i*(-1)**i*sum((f[j]*comb(i-1,2*j-1) for j in range(1,i//2+1)),F(0))
        q.append((3*(-1)**(i+1)*(F(1,2**i)-F(1,2))+s/2**i)
                 if f is HOT else (F(3,2)*(-1)**(i+1)+s))
    return q


def duality(order, invariant, mode=theta):
    """Exclude all C via coprimality of two polynomial Hankel determinants."""
    d = (order-2)//2  # Shift-two determinant uses degree 2d+2.
    h, l = [[residue(v) for v in mode(f, order)] for f in (HOT,COLD)]
    def series(t):
        q = [(h[j]-l[j]*pow(t,j,P))%P for j in range(order+1)]
        if not invariant: return q
        # Lagrange inversion of u=x/(1+t*x*x).
        return [0]+[sum(k*comb(i,(i-k)//2)*q[k]*pow(t,(i-k)//2,P)
                        for k in range(i,0,-2))*pow(i,-1,P)%P
                    for i in range(1,order+1)]
    def hankel(t,shift):
        q = series(t)
        return det_rank([[q[i+j+shift] for j in range(d+1)] for i in range(d+1)])[0]
    polys = []
    for shift in (1,2):
        m = (d+1)*(d+shift)
        assert m+1 < P
        poly = interpolate([hankel(t,shift) for t in range(m+1)])
        assert len(poly)==m+1, "degree loss modulo prime"
        # Check a non-interpolated evaluation as a guard against coding errors.
        assert sum(c*pow(m+1,j,P) for j,c in enumerate(poly))%P == hankel(m+1,shift)
        polys.append(poly)
    g = gcd(*polys)
    print(mode.__name__, 'invariant' if invariant else 'ordinary', 'jet',order, 'degree bound',d,
          'determinants (degree, constant, leading)',[(len(f)-1,f[0],f[-1]) for f in polys],
          'gcd degree',len(g)-1)
    assert len(g)==1


def ode(allow_rhs, cold_order):
    """A common Euler equation for q = w dp/dw at both ends of the axis."""
    h = list(map(residue, theta_w(HOT, 46)))
    c = [residue(F(3,2))] + [residue(-a) for a in theta_w(COLD, 2*cold_order)[1:]]
    # An equation sum_j P_j(w) D^j q = R(w) has (r+1+allow_rhs)(d+1)
    # unknowns. The hot constant and linear terms vanish when R=0.
    budget = len(h) + len(c) - 2*int(not allow_rhs)
    for r in (0,1,2,3,4,5,6,7,8,10,12):
        if r == 0 and not allow_rhs:
            continue
        d = budget//(r+1+int(allow_rhs))-1
        matrix = []
        for sign,coeffs in [(1,h),(-1,c)]:
            for n in range(len(coeffs)):
                row = []
                for k in range(d+1):
                    # Multiply the cold equation by w^(-d), then use u=1/w.
                    shift = k if sign==1 else d-k
                    i = n-shift
                    row.extend(coeffs[i]*pow(sign*i,j,P)%P if i>=0 else 0
                               for j in range(r+1))
                    if allow_rhs:
                        row.append(int(i==0))
                matrix.append(row)
        rank = det_rank(matrix)[1]
        print('ODE cold through y^'+str(cold_order), 'with RHS' if allow_rhs else 'homogeneous',
              'order',r,'degree',d,'rank',rank,'of',len(matrix[0]))
        assert rank==len(matrix[0])


def main():
    if not __debug__: raise ValueError('Keep asserts enabled.')
    assert all(P%q for q in range(2,isqrt(P)+1))
    rows = read_rows(DATA)
    high_temperature(rows)
    low_temperature(rows)
    extend_cold(rows)
    print('Independent 34-row overlap tests passed through v^34 and y^27.')
    print('Modulus',P,'verified prime by trial division.')
    assert theta(HOT,3) == [0,F(3,8),F(3,32),F(45,64)]
    assert theta(COLD,3) == [0,F(3,8),F(-9,32),F(9,32)]
    for order in (16,22):
        for invariant in (False, True): duality(order,invariant)
    for order in (34,46):
        for invariant in (False, True): duality(order,invariant,theta_w)
    for cold_order in (27,32):
        for allow_rhs in (True, False):
            ode(allow_rhs,cold_order)


if __name__ == '__main__': main()
