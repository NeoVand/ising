"""Optional dense check adapted from unified/field_spectrum.py.
Stores both excited traces, cylinder pressure and the top centered eigenvalue
in every symmetry-distinct momentum sector (both parities when h=0). Needs Python 3.11+, NumPy and SciPy.
L=2 uses two parallel bonds per transverse neighbour, as in the torus trace.
"""
from itertools import product
from math import fsum,log
import numpy as np
from scipy.linalg import eigvalsh

K = .221654626


def spectrum(L, *, field=0.0):
    n = L*L
    size = 1 << n
    states = np.arange(size, dtype=np.uint32)
    bits = (states[:, None] >> np.arange(n)) & 1
    count = bits.sum(axis=1)
    grid = np.arange(n).reshape(L, L)
    trans = {}
    for dx, dy in product(range(L), repeat=2):
        shift = np.roll(grid, (dx, dy), (0, 1)).ravel()
        trans[dx, dy] = (bits @ (1 << shift)).astype(np.uint32)
    full = size - 1
    h = 2*n - 2*(count[states ^ trans[1, 0]] + count[states ^ trans[0, 1]])
    diag = np.exp(.5*K*h + .5*field*(n-2*count))
    vertical = np.exp(K*(n-2*count))
    # Spin reversal ceases to commute with the transfer matrix at nonzero field.
    flips = range(2) if field == 0 else range(1)
    shifts = list(product(range(L), range(L), flips))
    group = np.stack([trans[x, y] ^ (full*f) for x,y,f in shifts])
    reps = states[group.min(axis=0) == states]
    stabilizers = group[:, reps] == reps
    orbit = len(shifts)/stabilizers.sum(axis=0)
    assert orbit.sum() == size
    eigen = []
    sector_max = {}
    for kx in range(L//2 + 1):
        for ky, parity in product(range(kx+1), flips):
            phase = np.array([(2*(kx*x + ky*y)+L*parity*f) % (2*L)
                              for x,y,f in shifts])
            allowed = ~np.any(stabilizers[phase != 0], axis=0)
            ix = reps[allowed]
            if not len(ix):
                continue
            coeff = np.exp((1j*np.pi/L)*phase)
            # The characters for a four-site circumference are exactly fourth
            # roots of unity. Remove trig residuals before large field weights.
            if L in (2,4):
                coeff = np.rint(coeff.real) + 1j*np.rint(coeff.imag)
            complex_sector = any(phase % L)
            mat = np.zeros((len(ix), len(ix)), dtype=complex if complex_sector else float)
            for j, chi in enumerate(coeff if complex_sector else coeff.real):
                mat += chi*vertical[ix[:, None] ^ group[j, ix]]
            q = np.sqrt(orbit[allowed]/len(shifts))*diag[ix]
            mat *= q[:, None]*q[None, :]
            # Check componentwise Hermiticity in units of the largest
            # pre-cancellation entry. Near-zero Fourier sums need an absolute
            # tolerance proportional to the weights in this sector.
            unit = len(shifts)*np.max(q)**2*max(vertical)
            assert np.max(np.abs(mat-mat.conj().T)) <= 1e-13*unit
            assert np.allclose(mat, mat.conj().T, rtol=1e-12, atol=1e-14*unit)
            w = eigvalsh(mat, overwrite_a=True, check_finite=False)
            multiplicity = len({(sx*a % L, sy*b % L)
                                for a,b in [(kx,ky),(ky,kx)]
                                for sx,sy in product([-1,1],repeat=2)})
            eigen.extend([w]*multiplicity)
            # Skip exactly the Perron state in the trivial representation.
            k = (ky,kx)
            top = w[-2] if k==(0,0) and parity==0 else w[-1]
            sector_max[k] = max(sector_max.get(k,0.0),float(top))
    lam = np.sort(np.concatenate(eigen))[::-1]
    assert len(lam) == size
    # Independent trace and squared trace. Apply the factorized vertical matrix.
    y = diag**2
    for i in range(n):
        z = y.reshape(-1,2,1 << i)
        y = (np.exp(2*K)*z + np.exp(-2*K)*z[:,::-1,:]).reshape(-1)
    checks = [np.exp(K*n)*sum(diag**2), np.dot(diag**2, y)]
    err = max(abs(sum(lam**j)/checks[j-1]-1) for j in [1,2])
    assert err < 1e-10 and lam.min() >= -1e-13*lam.max()
    if L <= 3:
        direct = eigvalsh(vertical[states[:,None] ^ states]*diag[:,None]*diag)
        assert np.max(abs(direct[::-1]-lam)) < 1e-12*lam[0]
    t = np.maximum(0,lam[1:]/lam[0])**L
    print(K,field,L,"trace",log(lam[0])/n,fsum(t),fsum(t*t),flush=True)
    for (a,b),m in sorted(sector_max.items()):
        print(K,field,L,"gap",a,b,log(lam[0]/m),flush=True)

if __name__ == "__main__":
    for K,field in [(.08,0),(.11,0),(.14,0),(.221654626,.50)]:
        for L in [2,3,4]:
            spectrum(L,field=field)
