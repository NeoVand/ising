# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath==1.3.0"]
# ///
"""Exact shifted spin sums and 60-digit character blocks. Run with uv run."""
from fractions import Fraction
from itertools import product
from mpmath import mp

mp.dps = 60
TOL = mp.mpf('1e-40')


def fmt(x):
    return mp.nstr(x, 10)


def check(nx, ny, n, p, b, r, d):
    # Give aligned/misaligned bonds weights p,b and +/- sites weights r,d.
    # Thus exp(2K)=p/b and exp(2h)=r/d. All spin sums below include the same
    # factor per site relative to the physical ones.
    size = nx * ny
    states = range(1 << size)
    sites = list(product(range(nx), range(ny)))
    origin = (0, 0)
    index = {xy: i for i, xy in enumerate(sites)}

    def translated_site(i, w):
        x, y = sites[i]
        return index[(x + w[0]) % nx, (y + w[1]) % ny]

    def translate(s, w):
        return sum(((s >> i) & 1) << translated_site(i, w)
                   for i in range(size))

    move = {w: [translate(s, w) for s in states] for w in sites}
    # For each orbit keep ONE shift per image, even for a nontrivial stabilizer.
    images = {}
    for s in states:
        if s == min(move[w][s] for w in sites):
            images[s] = {move[w][s]: w for w in sites}
    assert sum(map(len, images.values())) == len(states)

    def layer(s):
        weight = r ** s.bit_count() * d ** (size - s.bit_count())
        for i in range(size):
            for step in [(1, 0), (0, 1)]:
                j = translated_site(i, step)
                weight *= b if ((s >> i) ^ (s >> j)) & 1 else p
        return weight

    D = [layer(s) for s in states]

    def advance(row):
        # Multiply by A=V D using the tensor product of the two-spin kernels.
        out = row[:]
        for i in range(size):
            gap = 1 << i
            for base in range(0, len(states), 2 * gap):
                for j in range(base, base + gap):
                    u, v = out[j], out[j+gap]
                    out[j], out[j+gap] = p*u + b*v, b*u + p*v
        return [x*y for x, y in zip(out, D)]

    rows = {t: {} for t in (n, 2*n, 4*n)}
    for s in images:
        row = [int(s == t) for t in states]
        for t in range(1, 4*n+1):
            row = advance(row)
            if t in rows:
                rows[t][s] = row

    # Upward wrap from (x,t-1) to (x-w,0) means the post-stack spin at x
    # is the initial one at x-w, precisely move[w].
    Z = {t: {w: sum(len(images[s]) * rows[t][s][move[w][s]] for s in images)
             for w in sites} for t in rows}

    # Resolve a pair of distinct stacks with their top boundary spins
    # swapped. Do not implement this contraction by doubling the depth.
    undo = {}
    for s in images:
        for u, w in images[s].items():
            undo[u] = s, move[-w[0] % nx, -w[1] % ny]

    def double(w):
        return 2*w[0] % nx, 2*w[1] % ny

    cover = {}
    wrong = 0
    for t in (n, 2*n):
        for w in sites:
            cross = 0
            for s, orbit in images.items():
                z = move[w][s]
                cross += len(orbit) * sum(
                    rows[t][s][move[w][u]] * rows[t][root][rev[z]]
                    for u, (root, rev) in undo.items())
            assert cross == Z[2*t][double(w)]
            wrong += (cross != Z[2*t][w])
            den = Z[t][w]**2
            assert 0 < cross < den
            cover[t, w] = mp.mpf(cross) / den
    if nx == 2:
        assert wrong > 0

    # Sixth-root characters allow exact integer inversion by pairing
    # conjugate shifts and using the real parts 0.5 * cosine2.
    assert 6 % nx == 6 % ny == 0
    def exponent(q, w):
        return (q[0]*w[0]*(6//nx) + q[1]*w[1]*(6//ny)) % 6

    cosine2 = [2, 1, -1, -2, -1, 1]
    root = [mp.mpc(cosine2[i], [0, 1, 1, 0, -1, -1][i]*mp.sqrt(3))/2
            for i in range(6)]
    moment = {}
    for t in rows:
        for w in sites:
            assert Z[t][w] == Z[t][-w[0] % nx, -w[1] % ny]
        for q in sites:
            m = sum(cosine2[exponent(q, w)] * Z[t][w] for w in sites)
            assert m > 0 and m % (2 * size) == 0
            moment[q, t] = m // (2 * size)
        assert sum(moment[q, t] for q in sites) == Z[t][origin]

    # Independent symmetric transfer via Hamming distances, no powering or
    # seam contractions. Compress into orthonormal character orbit vectors.
    def vertical(s, u):
        m = (s ^ u).bit_count()
        return p**(size-m) * b**m

    eigen = {}
    for q in sites:
        basis = [s for s in images if all(exponent(q, w) == 0
                    for w in sites if move[w][s] == s)]
        T = mp.matrix(len(basis))
        for i, s in enumerate(basis):
            for j, u in enumerate(basis):
                phases = [0] * 6
                for a, w in images[u].items():
                    phases[exponent(q, w)] += vertical(s, a)
                h = sum(x*z for x, z in zip(phases, root) if x)
                ratio = mp.mpf(len(images[s])*D[s]*D[u]) / len(images[u])
                T[i, j] = h * mp.sqrt(ratio)
        assert mp.norm(T - T.H) / mp.norm(T) < TOL
        vals = list(mp.eighe(T, eigvals_only=True))
        assert min(vals) > 0
        eigen[q] = vals
    assert sum(map(len, eigen.values())) == len(states)
    lam = eigen[origin][-1]
    assert max(eigen[q][-1] for q in sites if q != origin) < lam
    err = max(abs(mp.fsum(y**t for y in eigen[q]) / moment[q, t] - 1)
              for t in rows for q in sites)
    assert err < TOL
    eigen[origin].pop()
    S = {(q,t): moment[q,t]/lam**t - int(q == origin)
         for q in sites for t in rows}
    U = {(w,t): mp.fsum(root[exponent(q,w)]*S[q,t] for q in sites)
         for w in sites for t in rows}
    shift_err = max(abs((1+U[w,t])*lam**t / Z[t][w] - 1)
                    for w in sites for t in rows)
    cover_err = max(abs((1+U[double(w),2*t])/(1+U[w,t])**2 - cover[t,w])
                    for w in sites for t in (n,2*n))
    assert max(shift_err, cover_err) < TOL
    assert all(abs(U[w,t]) <= U[origin,t].real + TOL for w,t in U)

    # A finite two-moment certificate. L=sqrt(T) is observable from 2n
    # and lambda_0, with no knowledge of the largest centered eigenvalue.
    def certificate(q):
        s, t = S[q,n], S[q,2*n]
        a = (max(eigen[q])/lam)**n
        omitted = mp.fsum((y/lam)**n for y in eigen[q][:-1])
        L = mp.sqrt(t)
        epsilon = s - L
        assert epsilon > 0
        assert a*a <= t + TOL
        assert epsilon <= omitted + TOL
        assert s - t/s <= 2*epsilon + TOL
        assert t <= a*s + TOL
        assert abs(a-L) <= epsilon + TOL
        assert abs(s-a-omitted) < TOL
        assert omitted <= 2*epsilon + TOL
        # Stronger one-sided bound from T <= a*S.
        assert omitted <= s - t/s + TOL
        return omitted, epsilon

    cert = [certificate(q) for q in sites]
    print(f'{nx}x{ny}x{n} exp(2K)={Fraction(p,b)} exp(2h)={Fraction(r,d)}')
    print('  exact swapped-stack and integer sector checks passed,',
          f'{wrong}/{2*size} would fail without doubling the shift')
    print('  all block dimensions:', ' '.join(str(len(eigen[q])+int(q==origin)) for q in sites))
    print('  max relative sector and shift residuals, absolute cover residual:',
          fmt(err), fmt(shift_err), fmt(cover_err))
    print('  max omitted weight / total centered sector weight:',
          fmt(max(o / S[q,n] for (o,e), q in zip(cert, sites))))
    print('  max omitted weight / (2 epsilon):', fmt(max(o/(2*e) for o,e in cert)))
    print('  sum of omitted weights, sum of bounds:',
          fmt(mp.fsum(o for o,e in cert)), fmt(mp.fsum(2*e for o,e in cert)), flush=True)


if __name__ == '__main__':
    for case in [(2,3,3,3,2,4,3), (3,3,3,3,2,4,3), (3,3,3,2,1,3,2)]:
        check(*case)
