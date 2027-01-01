"""Independent floating-point illustration of Eq. (A), not a certificate.
Run with Python 3 and NumPy. No files or external data are required.
"""
import numpy as np

width = 3
area = width**2
states = 1 - 2*((np.arange(1 << area)[:, None] >> np.arange(area)) & 1)
layers = states.reshape((-1, width, width))
plane = sum((layers*np.roll(layers, 1, axis=i)).sum((1, 2)) for i in (1, 2))
vertical = states @ states.T
mag = states.sum(1)
assert len(states) == 512 and plane.max() == 18 and vertical.max() == 9


def pressure_gap(k, h):
    e = k*plane + h*mag
    t = np.exp(k*vertical + (e[:, None]+e[None, :])/2)
    vals = np.linalg.eigvalsh(t)
    assert vals[0] > 0
    assert np.isclose(vals.sum(), np.trace(t), atol=0, rtol=1e-12)
    return np.array([np.log(vals[-1])/area, np.log(vals[-1]/vals[-2])])


print("K a b twice_logcosh_change twice_pressure_change gap_change")
for kappa in [.10, .20, .30]:
    for a, b in [(0., .10), (.10, .20)]:
        dp, dg = pressure_gap(kappa, b) - pressure_gap(kappa, a)
        dc = np.log(np.cosh(b)/np.cosh(a))
        assert 2*dc <= 2*dp + 1e-12 and 2*dp <= dg + 1e-12
        print(f"{kappa:.2f} {a:.2f} {b:.2f} {2*dc:.8f} {2*dp:.8f} {dg:.8f}")
