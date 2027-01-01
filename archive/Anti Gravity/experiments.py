# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2", "scipy>=1.13"]
# ///
"""Reproducible verification script for all new numerical results and diagnostics
in the Anti Gravity review folder. Read-only with respect to the repository.

Run from repository root:
    uv run "Anti Gravity/experiments.py"
"""
from fractions import Fraction
from itertools import product
from math import log, sqrt
from pathlib import Path
import sys
sys.dont_write_bytecode = True
import numpy as np
from scipy.linalg import eigvalsh

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "unified"))
from bulk import coeffs, bulk, K as K_3D  # noqa: E402


def exp1_3d_covers_n2():
    """Exact transfer-matrix comparison of p_111, p_112, p_{1,2}, p_{1,2,3} at n=2 in 3D."""
    print("=" * 72)
    print("1. 3D Cubic Ising Multi-Seam Covers at n=2 (K = 0.221654626)")
    print("=" * 72)
    G = coeffs()
    n = 2
    d = n * n

    def cover_Z(h, use_x, use_y, use_z):
        if not use_x and not use_y:
            N = 1 << d
            st = np.arange(N, dtype=np.uint32)
            bits = (st[:, None] >> np.arange(d)) & 1
            cnt = bits.sum(axis=1)
            grid = np.arange(d).reshape(n, n)
            tx = (bits @ (1 << np.roll(grid, 1, 0).ravel())).astype(np.uint32)
            ty = (bits @ (1 << np.roll(grid, 1, 1).ravel())).astype(np.uint32)
            e_in = 2 * d - 2 * (cnt[st ^ tx] + cnt[st ^ ty])
            diag = np.exp(0.5 * (K_3D * e_in + h * (d - 2 * cnt)))
            vert = np.exp(K_3D * (d - 2 * cnt))
            T = vert[st[:, None] ^ st] * diag[:, None] * diag[None, :]
            w = eigvalsh(T)
            power = 2 * n if use_z else n
            return log(np.sum((w / w[-1]) ** power)) + power * log(w[-1])

        M = 2 * d
        N = 1 << M
        st = np.arange(N, dtype=np.uint32)
        e_in = np.zeros(N, dtype=np.int32)
        for s in range(2):
            for x in range(n):
                for y in range(n):
                    u = s * d + x * n + y
                    nx = (x + 1) % n
                    nsx = s ^ (1 if (use_x and x == n - 1) else 0)
                    vx = nsx * d + nx * n + y
                    e_in += 1 - 2 * (((st >> u) ^ (st >> vx)) & 1).astype(np.int32)
                    ny = (y + 1) % n
                    nsy = s ^ (1 if (use_y and y == n - 1) else 0)
                    vy = nsy * d + x * n + ny
                    e_in += 1 - 2 * (((st >> u) ^ (st >> vy)) & 1).astype(np.int32)
        cnt = np.zeros(N, dtype=np.int32)
        for b in range(M):
            cnt += ((st >> b) & 1).astype(np.int32)
        diag = np.exp(0.5 * (K_3D * e_in + h * (M - 2 * cnt)))
        vert = np.exp(K_3D * (M - 2 * cnt))
        T = vert[st[:, None] ^ st] * diag[:, None] * diag[None, :]
        mask = (1 << d) - 1
        swap_idx = ((st & mask) << d) | (st >> d)
        w, V = np.linalg.eigh(T)
        lam0 = w[-1]
        if not use_z:
            return log(np.sum((w / lam0) ** n)) + n * log(lam0)
        signs = np.sum(V * V[swap_idx, :], axis=0)
        return log(np.sum(signs * (w / lam0) ** n)) + n * log(lam0)

    print("   h      p111-P34       Phat-P34      p{1,2,3}-P34   |Phat|/|p123|")
    for h in (0.25, 0.50, 1.00):
        p_ref, _ = bulk(h, G)
        p111 = cover_Z(h, False, False, False) / (n ** 3)
        p112 = cover_Z(h, False, False, True) / (2 * n ** 3)
        p123 = cover_Z(h, True, True, True) / (2 * n ** 3)
        phat = 3 * p112 - 2 * p111
        e111, ehat, e123 = p111 - p_ref, phat - p_ref, p123 - p_ref
        print(f" {h:4.2f}  {e111:+.6e}  {ehat:+.6e}  {e123:+.6e}     {abs(ehat)/abs(e123):6.2f}x")


def exp2_2d_onsager_diagonal_cancellation():
    """Exact 2D Onsager test of Phat, p_{1,2}, and Pbar = (Phat + p_{1,2})/2."""
    print("\n" + "=" * 72)
    print("2. 2D Exact Onsager Test (K = 0.35 < Kc, h = 0): Diagonal Cancellation")
    print("=" * 72)
    K = 0.35
    c2, s2 = np.cosh(2 * K) ** 2, np.sinh(2 * K)
    m = 400
    x = (np.arange(m) + 0.5) * (2 * np.pi / m)
    c = np.cos(x)
    P_ref = log(2) + 0.5 * np.mean(np.log(c2 - s2 * (c[:, None] + c[None, :])))
    xi_ax = np.arccosh(c2 / s2 - 1)
    xi_diag = 2 * np.arccosh(0.5 * c2 / s2)
    print(f"xi_ax = {xi_ax:.5f}, xi_diag = {xi_diag:.5f}, 2*xi_ax = {2*xi_ax:.5f}")

    def p_rect(nx, ny):
        V = nx * ny
        vals = []
        for a, b in product((0, 1), repeat=2):
            kx = 2 * np.pi * (np.arange(nx) + 0.5 * a) / nx
            ky = 2 * np.pi * (np.arange(ny) + 0.5 * b) / ny
            D = c2 - s2 * (np.cos(kx)[:, None] + np.cos(ky)[None, :])
            vals.append(V * log(2) + 0.5 * np.sum(np.log(D)))
        m0 = max(vals)
        tot = -np.exp(vals[0] - m0) + sum(np.exp(v - m0) for v in vals[1:])
        return (m0 + log(0.5 * tot)) / V

    def p_skew(n):
        V = 2 * n * n
        m1, m2 = np.meshgrid(np.arange(2 * n), np.arange(2 * n), indexing="ij")
        mask = (m1 + m2) % 2 == 0
        pts1, pts2 = m1[mask], m2[mask]
        vals = []
        for a, b in product((0, 1), repeat=2):
            kx = (np.pi / n) * (pts1 + 0.5 * (a + b))
            ky = (np.pi / n) * (pts2 + 0.5 * (a - b))
            D = c2 - s2 * (np.cos(kx) + np.cos(ky))
            vals.append(V * log(2) + 0.5 * np.sum(np.log(D)))
        m0 = max(vals)
        tot = -np.exp(vals[0] - m0) + sum(np.exp(v - m0) for v in vals[1:])
        return (m0 + log(0.5 * tot)) / V

    print("  n     p11-P          Phat-P         p{1,2}-P       Pbar-P         Phat/p{1,2}")
    for n in (5, 10, 15, 20, 25, 30):
        p11, p12, pxy = p_rect(n, n), p_rect(n, 2 * n), p_skew(n)
        phat = 2 * p12 - p11
        pbar = 0.5 * (phat + pxy)
        print(f" {n:2d}  {p11-P_ref:+.6e}  {phat-P_ref:+.6e}  {pxy-P_ref:+.6e}  {pbar-P_ref:+.6e}  {(phat-P_ref)/(pxy-P_ref):+.6f}")


def exp3_goe_level_statistics():
    """Level-spacing ratio <r> of the 3D Ising 3x5 transfer matrix (no Q4 symmetry)."""
    print("\n" + "=" * 72)
    print("3. Quantum Chaos / GOE Level Statistics of 3D Ising 3x5 Transfer Matrix")
    print("=" * 72)
    Lx, Ly = 3, 5
    n = Lx * Ly
    size = 1 << n
    full = size - 1
    st = np.arange(size, dtype=np.uint32)
    bits = (st[:, None] >> np.arange(n)) & 1
    cnt = bits.sum(axis=1)
    grid = np.arange(n).reshape(Lx, Ly)
    trans = {
        (dx, dy): (bits @ (1 << np.roll(grid, (dx, dy), (0, 1)).ravel())).astype(np.uint32)
        for dx in range(Lx) for dy in range(Ly)
    }
    ref_x = (bits @ (1 << grid[::-1, :].ravel())).astype(np.uint32)
    e_in = 2 * n - 2 * (cnt[st ^ trans[1, 0]] + cnt[st ^ trans[0, 1]])

    elems, chars = [], []
    for dx in range(Lx):
        for dy in range(Ly):
            for rx in (0, 1):
                for f in (0, 1):
                    g = trans[dx, dy]
                    if rx:
                        g = ref_x[g]
                    if f:
                        g = g ^ full
                    elems.append(g)
                    chars.append(np.exp(2j * np.pi * dy / Ly))
    group = np.stack(elems)
    chars = np.array(chars)
    reps = st[group.min(axis=0) == st]
    stab = group[:, reps] == reps
    orb = len(elems) / stab.sum(axis=0)
    allowed = np.abs(chars @ stab) > 1e-9
    ix = reps[allowed]

    for K in (K_3D, 0.35):
        diag = np.exp(0.5 * K * e_in)
        vert = np.exp(K * (n - 2 * cnt))
        mat = np.zeros((len(ix), len(ix)), dtype=complex)
        for j, chi in enumerate(chars):
            mat += chi * vert[ix[:, None] ^ group[j, ix]]
        q = np.sqrt(orb[allowed] / len(elems)) * diag[ix]
        mat *= q[:, None] * q[None, :]
        w = eigvalsh(mat)
        E = np.sort(-np.log(w[w > 0]))
        mid = E[len(E) // 4 : 3 * len(E) // 4]
        s = np.diff(mid)
        r = np.minimum(s[:-1], s[1:]) / np.maximum(s[:-1], s[1:])
        print(f"K={K:<11}  sector dim={len(ix)}  <r> = {np.mean(r):.4f}  (Poisson=0.3863, GOE=0.5307)")


def exp4_g_function_rational_bounds():
    """Smallest-denominator rationals inside 2024 3D Ising bootstrap intervals."""
    print("\n" + "=" * 72)
    print("4. G-Function Monodromy Test: Smallest Rationals in 2024 CFT Intervals")
    print("=" * 72)
    intervals = [
        ("Delta_sigma", 0.518148806 - 2.4e-8, 0.518148806 + 2.4e-8),
        ("Delta_eps  ", 1.41262528 - 2.9e-7, 1.41262528 + 2.9e-7),
        ("alpha_3D   ", 2 - 3 / (3 - (1.41262528 - 2.9e-7)), 2 - 3 / (3 - (1.41262528 + 2.9e-7))),
    ]
    for name, a, b in intervals:
        lo, hi = min(a, b), max(a, b)
        best = None
        for q in range(1, 10000):
            p = int(lo * q) + 1
            if lo <= p / q <= hi:
                best = Fraction(p, q)
                break
        print(f"{name}: [{lo:.10f}, {hi:.10f}]  ->  simplest rational = {best.numerator}/{best.denominator}")


def exp5_exact_2d_square_amplitude():
    """Verify exact 2D critical Ising square amplitude A_sq = log(2^(-1/2) + 2^(1/4))."""
    print("\n" + "=" * 72)
    print("5. Exact 2D Critical Square Amplitude A_sq = lim H_n = -2 zeta'_LY(0)")
    print("=" * 72)
    q = np.exp(-np.pi)
    t3 = 1 + 2 * sum(q ** (n * n) for n in range(1, 30))
    t4 = 1 + 2 * sum(((-1) ** n) * q ** (n * n) for n in range(1, 30))
    t2 = 2 * (q ** 0.25) * sum(q ** (n * (n + 1)) for n in range(30))
    eta = (q ** (1 / 12)) * np.prod([1 - q ** (2 * n) for n in range(1, 50)])
    Z = 0.5 * (t2 + t3 + t4) / eta
    exact = log(2 ** (-0.5) + 2 ** 0.25)
    print(f"Theta-function log Z(i) = {log(Z):.15f}")
    print(f"Closed form             = {exact:.15f}  (compare entropy.txt H_12 = 0.641092)")


if __name__ == "__main__":
    exp1_3d_covers_n2()
    exp2_2d_onsager_diagonal_cancellation()
    exp3_goe_level_statistics()
    exp4_g_function_rational_bounds()
    exp5_exact_2d_square_amplitude()
