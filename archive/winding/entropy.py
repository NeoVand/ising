"""Finite-size pressure correction via entropy, plus an exactly soluble control."""
from pathlib import Path
import sys
from math import log, sqrt
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'critical'))
import numpy as np
from scipy.linalg import eigvalsh
from scipy.special import entr
from spectrum import spectrum, K


def compute(lam, n, d):
    assert lam[0] > 0 and min(lam) > -1e-12*lam[0]
    s = (np.maximum(0,lam)/lam[0])**n
    p = (n*log(lam[0])+log(s.sum()))/n**d
    h = entr(s/s.sum()).sum()
    corrected = p-h/n**d
    return p, h, corrected


def strip(n, k):
    # Fully periodic square torus. L=2 has parallel edges.
    a = np.arange(1<<n)
    mask = (1<<n)-1
    delta = n-2*np.bitwise_count(a).astype(float)
    v = np.exp(.5*k*delta[a^(((a<<1)&mask)|(a>>(n-1)))])
    T = v[:,None]*v[None,:]*np.exp(k*delta[a[:,None]^a[None,:]])
    return eigvalsh(T, overwrite_a=True, check_finite=False)[::-1]


if __name__ == '__main__':
    kc = .5*log(1+sqrt(2))
    exact = .5*log(2) + 2*.91596559417721901505/np.pi
    print('Periodic square critical, K =',kc,'p =',exact)
    print('n   p_n            entropy        p_corrected    raw_error        corrected_error')
    for n in range(2,13):
        p,h,q = compute(strip(n,kc),n,2)
        print(f'{n:2d} {p:.12f} {h:.12f} {q:.12f} {p-exact: .10f} {q-exact: .10f}',flush=True)
    print('Cubic, K =',K,'(literal), bulk p unknown')
    print('n   p_n            entropy        p_corrected')
    for n in [2,3,4]:
        p,h,q = compute(spectrum(n,return_eigenvalues=True),n,3)
        print(f'{n:2d} {p:.12f} {h:.12f} {q:.12f}',flush=True)
