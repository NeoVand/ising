"""Pressure-free magnetic comparison on actual small boxes, separate from the synthetic moment test."""
from math import log, log1p, sqrt
from functools import lru_cache
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import eigvalsh
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'critical'))
from spectrum import K, spectrum


def square_spectrum(n, h):
    k = .5*log(1+sqrt(2))
    a = np.arange(1 << n)
    delta = n-2*np.bitwise_count(a).astype(float)
    wall = a ^ (((a << 1) & ((1 << n)-1)) | (a >> (n-1)))
    v = np.exp(.5*(k*delta[wall]+h*delta))
    T = v[:, None]*v[None, :]*np.exp(k*delta[a[:, None] ^ a[None, :]])
    return eigvalsh(T, overwrite_a=True, check_finite=False)[::-1]


@lru_cache(None)
def read(d, n, x):
    # Use the same field in the two boxes. No estimated lattice-to-continuum
    # amplitude, no pressure. 2.48 selects a grid only, not an exact exponent.
    h = x/n**(1.875 if d==2 else 2.48)
    w = square_spectrum(n, h) if d==2 else spectrum(n, field=h, return_eigenvalues=True)
    assert w[-1] >= -1e-12*w[0]
    t = np.maximum(w[1:]/w[0], 0)**n
    S1, S2 = log1p(t.sum()), log1p(t@t)
    logz = n*log(w[0])+S1
    W = S1-S2/2
    assert W > 0
    return logz, W, -log(t[0])


def test(d,n):
    z0,W0,_ = read(d,n,0)
    def L(x):
        return read(d,n,x)[0]-z0
    for x in (.5, 1, 2):
        y0,y1,y2 = L(x),L(2*x),L(4*x)
        amp = (y1-y0)**2/(y2-2*y1+y0)-y0
        _,W,gap = read(d,n,x)
        W2 = read(d,n,2*x)[1]
        diff = W-W2
        assert diff > 0 and W2 < W < W0
        print(f'{d} {n:2d} {x:4.1f} {amp: .8f} {W:.9f} {W2:.9f} {gap:10.6f} '
              f'{-log(W):10.6f} {-log(diff):10.6f}',flush=True)


if __name__ == '__main__':
    print('Periodic boxes, natural logarithms. h=x/n^y. W=log Z(n)-0.5 log Z(n,n,...,2n).')
    print('A3 uses fields h,2h,4h. No analytic background subtraction.')
    print('d  n    x       A3          W(h)        W(2h)     n*gap(h)   -log W(h)  -log[W-W2]')
    print('d=2, K=log(1+sqrt(2))/2, y=15/8')
    for n in [4,8,11]:
        test(2,n)
    print(f'd=3, K={K} literal, y=2.48 illustrative grid')
    for n in [2,3,4]:
        test(3,n)
