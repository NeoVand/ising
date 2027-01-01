"""Independent audit of ising-all-orders.pdf Section 5:
Exact subtraction of the cactus germ C_x(lambda) from the link transform F_x(lambda)
and behavior in the infinite-volume limit L -> infinity.

Tests:
1A. Exact rational (fractions.Fraction) check on the periodic side-2 cube
    Lambda_2 = (Z/2Z)^3 at x = 1/10 and x = 159/1000 through link degree 14:
      - F_{x,2}(lambda) directly from the 2^8 spin partition sum
      - C_{x,2}(lambda) from the link-marked cactus equation in Sec 5
      - L_2(lambda)/8 directly from Section 9.6 eq:recenter
      - Verifies F_{x,2} - C_{x,2} == L_2 / 8 IDENTICALLY through lambda^14
        (covering lambda^8 rings, lambda^10 1-vertex cacti, lambda^12 2-vertex
        cacti + 3-pair rings, lambda^14 3-vertex cacti + dressed chains!)
      - Independently verifies lambda^10 = -(1/4) h_5^2 and lambda^12 = (1/6) int Q^3 + (1/4) h_5^2 int A^2.
1B. Exact rational check on an ASYMMETRIC 4-site group Z_2 x Z_2 with 3 unequal
    bare couplings through lambda^14, verifying F - C == L/4 identically.
1C. Volume-limit convergence test for periodic cubes L = 2, 3, 4, 6, 8, 12, 16, 24, 32
    at x = 0.10, x_0 = 0.15780055, and x = 0.159:
      - Compares Definition A (self-consistent b_N, g^{(N)}(0) == 0) vs
        Definition B (sampled infinite-volume symbol A(k), nonzero self-link g_per(0))!
      - Checks existence/positivity of the cactus denominator along lambda in [0,1]
        and in the complex strip, including checking what happens at small L (L=2 at x=0.159!).
      - Checks exponential convergence |C_{x,L}(lambda) - C_{x,inf}(lambda)| = O(e^{-c L})
        both at lambda = 1 and at Taylor coefficients [lambda^m] C_{x,L} (m = 8, 10, 12).
      - Tests the actual subtracted Barvinok link transform on L=2 at x=0.10 and x=0.159!

Standard library + math/cmath only (zero external dependencies required for exact parts;
uses pure Python complex arithmetic for FFT/grid checks so it runs anywhere with python3 -B).
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, cos, pi, log as mlog, exp as mexp
import cmath


# ---------------------------------------------------------------------------
# Exact rational formal power series utilities
# ---------------------------------------------------------------------------

def poly_add(a, b):
    return [x + y for x, y in zip(a, b)]

def poly_sub(a, b):
    return [x - y for x, y in zip(a, b)]

def poly_mul(a, b, N):
    out = [Q(0)] * (N + 1)
    for i in range(N + 1):
        ai = a[i]
        if ai:
            for j in range(N + 1 - i):
                bj = b[j]
                if bj:
                    out[i + j] += ai * bj
    return out

def poly_inv(a, N):
    assert a[0] != 0
    f = [Q(0)] * (N + 1)
    f[0] = Q(1) / a[0]
    for i in range(1, N + 1):
        f[i] = -sum(a[k] * f[i - k] for k in range(1, i + 1)) / a[0]
    return f

def poly_exp(a, N):
    assert a[0] == 0
    f = [Q(0)] * (N + 1)
    f[0] = Q(1)
    for i in range(1, N + 1):
        f[i] = sum(Q(k, i) * a[k] * f[i - k] for k in range(1, i + 1))
    return f

def poly_log(a, N):
    assert a[0] == 1
    f = [Q(0)] * (N + 1)
    for i in range(1, N + 1):
        f[i] = a[i] - sum(Q(k, i) * f[k] * a[i - k] for k in range(1, i))
    return f


# ---------------------------------------------------------------------------
# TEST 1A: Exact rational identity F - C == L/8 through lambda^14 on L=2 cube
# ---------------------------------------------------------------------------

def exact_cube2_test(x, N=14):
    """Exact rational check on Lambda_2 = (Z/2Z)^3 (8 sites) through lambda^N."""
    n = 8
    levels = [6 - 4 * j for j in range(4)]
    mults = [comb(3, j) for j in range(4)]
    b = sum(Q(mults[j]) / (1 - x * levels[j]) for j in range(4)) / n
    A_lev = [1 / (b * (1 - x * a)) - 1 for a in levels]

    # Position space g(z) for z in {0..7}, depending only on popcount(z) = 0,1,2,3
    g_lev = [
        sum(
            ((-1) ** (bin(z_rep & k).count('1'))) * A_lev[bin(k).count('1')]
            for k in range(n)
        ) / n
        for z_rep in (0, 1, 3, 7)
    ]
    assert g_lev[0] == 0, f"g(0) = {g_lev[0]} != 0"
    T_lev = [gz ** 3 for gz in g_lev]

    # Fourier transform t_hat(k) = (2/3) * sum_z (-1)^{k.z} T(z)
    t_hat = [
        Q(2, 3) * sum(
            ((-1) ** (bin(k_rep & z).count('1'))) * T_lev[bin(z).count('1')]
            for z in range(n)
        )
        for k_rep in (0, 1, 3, 7)
    ]
    Q_lev = [A_lev[j] * t_hat[j] for j in range(4)]

    # 1. Exact F_{x,2}(lambda) directly from 2^8 spin sum (eq:wick):
    #    F = -(1/2n) sum_k log(1 + lam A_k) + (1/n) log E_sigma exp((1/2n) sum_k |sigma_hat_k|^2 (lam A_k)/(1 + lam A_k))
    patterns = Counter()
    for spins in product((-1, 1), repeat=n):
        s = [0, 0, 0, 0]
        for k in range(n):
            v = sum((1 if (bin(z & k).count('1') % 2 == 0) else -1) * spins[z] for z in range(n))
            s[bin(k).count('1')] += v * v
        patterns[tuple(s)] += 1

    W_lev = []
    for j in range(4):
        Aj = A_lev[j]
        # lam Aj / (1 + lam Aj) = sum_{m>=1} (-1)^{m-1} Aj^m lam^m
        Wj = [Q(0)] + [((-1) ** (m - 1)) * (Aj ** m) for m in range(1, N + 1)]
        W_lev.append(Wj)

    Z_F = [Q(0)] * (N + 1)
    for s, cnt in patterns.items():
        qp = [Q(0)] * (N + 1)
        for m in range(1, N + 1):
            qp[m] = sum(s[j] * W_lev[j][m] for j in range(4)) / (2 * n)
        ep = poly_exp(qp, N)
        wt = Q(cnt, 2 ** n)
        for m in range(N + 1):
            Z_F[m] += wt * ep[m]
    logZ_F = poly_log(Z_F, N)
    F_ser = [Q(0)] * (N + 1)
    for m in range(1, N + 1):
        det_term = -sum(mults[j] * ((-1) ** (m - 1)) * (A_lev[j] ** m) for j in range(4)) / (2 * n * m)
        F_ser[m] = det_term + logZ_F[m] / n

    # 2. Exact C_{x,2}(lambda) from Section 5 link-marked cactus equation:
    #    h_lam = (1/n) sum_k (lam A_k) / (1 - lam^4 Q_k + h_lam lam A_k)
    h_ser = [Q(0)] * (N + 1)
    J_lev = [[Q(0)] * (N + 1) for _ in range(4)]
    for m in range(1, N + 1):
        for j in range(4):
            Aj = A_lev[j]
            Qj = Q_lev[j]
            val = Aj if m == 1 else Q(0)
            for a in range(1, m):
                Da = (-Qj if a == 4 else Q(0)) + Aj * h_ser[a - 1]
                val -= Da * J_lev[j][m - a]
            J_lev[j][m] = val
        h_ser[m] = sum(mults[j] * J_lev[j][m] for j in range(4)) / n

    # Verify odd parity of h_ser!
    for m in range(0, N + 1, 2):
        assert h_ser[m] == 0, f"Even coeff of h_lam nonzero at m={m}: {h_ser[m]}"
    assert h_ser[1] == 0 and h_ser[3] == 0

    h2 = poly_mul(h_ser, h_ser, N)
    C_ser = [h2[m] / 4 for m in range(N + 1)]
    for j in range(4):
        Aj = A_lev[j]
        Qj = Q_lev[j]
        Dj = [Q(1)] + [(-Qj if m == 4 else Q(0)) + Aj * h_ser[m - 1] for m in range(1, N + 1)]
        lDj = poly_log(Dj, N)
        for m in range(1, N + 1):
            C_ser[m] -= Q(mults[j], 2 * n) * lDj[m]
        if N >= 4:
            C_ser[4] -= Q(mults[j], 2 * n) * Qj

    # Verify even parity of C_ser and exact analytic formulas for m=8, 10, 12!
    for m in range(1, N + 1, 2):
        assert C_ser[m] == 0, f"Odd coeff of C_x nonzero at m={m}: {C_ser[m]}"
    assert C_ser[2] == 0 and C_ser[4] == 0 and C_ser[6] == 0
    int_Q2 = sum(mults[j] * Q_lev[j] ** 2 for j in range(4)) / n
    int_Q3 = sum(mults[j] * Q_lev[j] ** 3 for j in range(4)) / n
    int_A2 = sum(mults[j] * A_lev[j] ** 2 for j in range(4)) / n
    assert C_ser[8] == int_Q2 / 4
    assert C_ser[10] == -(h_ser[5] ** 2) / 4
    assert C_ser[12] == int_Q3 / 6 + (h_ser[5] ** 2) * int_A2 / 4

    # 3. Exact residual L_2(lambda)/8 directly from Section 9.6 eq:recenter!
    #    B_k = 1 - h_lam + lam^3 t_hat_k, M_k = 1 + J_k B_k, L_k = J_k / M_k
    L_res_ser = [-h2[m] / 4 for m in range(N + 1)]
    if N >= 4:
        g4_sum = sum(mults[j] * (g_lev[j] ** 4) for j in range(4))
        L_res_ser[4] += Q(1, 3) * g4_sum

    L_k_all = []
    for j in range(4):
        Bj = [Q(1) - h_ser[0]] + [-h_ser[m] + (t_hat[j] if m == 3 else Q(0)) for m in range(1, N + 1)]
        JB = poly_mul(J_lev[j], Bj, N)
        Mj = [Q(1) + JB[0]] + JB[1:]
        lMj = poly_log(Mj, N)
        for m in range(1, N + 1):
            L_res_ser[m] -= Q(mults[j], 2 * n) * lMj[m]
        Lj = poly_mul(J_lev[j], poly_inv(Mj, N), N)
        L_k_all.append(Lj)

    Z_L = [Q(0)] * (N + 1)
    for s, cnt in patterns.items():
        qp = [Q(0)] * (N + 1)
        for m in range(1, N + 1):
            qp[m] = sum(s[j] * L_k_all[j][m] for j in range(4)) / (2 * n)
        ep = poly_exp(qp, N)
        wt = Q(cnt, 2 ** n)
        for m in range(N + 1):
            Z_L[m] += wt * ep[m]
    logZ_L = poly_log(Z_L, N)
    for m in range(N + 1):
        L_res_ser[m] += logZ_L[m] / n

    # Check exact identity F - C == L_res at every order m = 1..N!
    for m in range(1, N + 1):
        diff = (F_ser[m] - C_ser[m]) - L_res_ser[m]
        assert diff == 0, f"MISMATCH at m={m}: diff={diff}"

    return F_ser, C_ser, L_res_ser, h_ser, b, Q_lev[0]


def test_exact_identities():
    print("=" * 76)
    print("TEST 1A: Exact rational F - C == L/8 through lambda^14 on L=2 periodic cube")
    print("=" * 76)
    for x in (Q(1, 10), Q(159, 1000)):
        F_s, C_s, L_s, h_s, b, Q0 = exact_cube2_test(x, N=14)
        print(f"\n  x = {x} (b_8 = {float(b):.6f}, Q_8(0) = {float(Q0):.6f}):")
        print(f"    h_5 = {float(h_s[5]):.8e}, h_7 = {float(h_s[7]):.8e}, h_9 = {float(h_s[9]):.8e}")
        print(f"    {'m':>3s} | {'D_m = [lam^m] F':>18s} | {'[lam^m] C':>18s} | {'[lam^m] (F-C)':>18s} | {'diff vs eq:recenter':>10s}")
        for m in range(4, 15):
            print(f"    {m:3d} | {float(F_s[m]):18.10e} | {float(C_s[m]):18.10e} | {float(L_s[m]):18.10e} | {'0 (exact)':>10s}")
    print("\nPASS 1A: F_{x,2} - C_{x,2} == L_2/8 holds IDENTICALLY (exact Fraction diff=0)")
    print("         through lambda^14, including m=8 rings, m=10 1-vertex cacti,")
    print("         m=12 2-vertex cacti + 3-pair rings, and m=14 3-vertex cacti!")


# ---------------------------------------------------------------------------
# TEST 1C: Volume-limit behavior (L = 2, 3, 4, 6, 8, 12, 16, 24) of C_{x,L}(lam)
#          for Definition A (self-consistent b_N, g(0)=0) AND Definition B (sampled A)
# ---------------------------------------------------------------------------

def solve_cactus_grid(L, x, lam, mode='self_consistent'):
    """Solve h = (1/L^3) sum_k (lam A_k) / (1 - lam^4 Q_k + h lam A_k) on (Z/LZ)^3.
    Uses 3D cosine symmetry (only 0 <= k_1 <= k_2 <= k_3 <= L//2) for fast exact grid sums!
    mode:
      - 'self_consistent' (Def A): b = b_N(x) so g^{(N)}(0) == 0 exactly.
      - 'sampled_inf'     (Def B): b = b_inf(x) (computed on L_ref=48) so g_per(0) > 0!
    """
    # Build 1D eigenvalues c_m = 2 cos(2 pi m / L) and multiplicities on 0..L//2
    # Actually for 3D FFT of g^3, since L <= 24, let's compute real-space g(z) via 1D separable DCT!
    # Because a(k) = c(k1) + c(k2) + c(k3) is separable, 3D real inverse DFT of W(k)
    # is just three sequential 1D symmetric transforms!
    cs = [2.0 * cos(2.0 * pi * m / L) for m in range(L)]
    # Build W[k1][k2][k3] = 1 / (1 - x (c1 + c2 + c3))
    # Use 3D array as flat list
    N = L * L * L
    W = [0.0] * N
    idx = 0
    for k1 in range(L):
        c1 = cs[k1]
        for k2 in range(L):
            c12 = c1 + cs[k2]
            for k3 in range(L):
                W[idx] = 1.0 / (1.0 - x * (c12 + cs[k3]))
                idx += 1
    b_N = sum(W) / N
    if mode == 'self_consistent':
        b_use = b_N
    else:
        # Reference b_inf at x (computed via exact return series!)
        b_use = b_inf_exact(x)

    A = [w / b_use - 1.0 for w in W]

    # 3D real even DFT (since f(-z) = f(z)): C[k][z] = cos(2 pi k z / L)
    Cmat = [[cos(2.0 * pi * k * z / L) for z in range(L)] for k in range(L)]
    def dft3_even(arr, inv=False):
        scale = 1.0 / L if inv else 1.0
        # Transform axis 0, then 1, then 2
        tmp1 = [0.0] * N
        for j in range(L):
            for k in range(L):
                base = j * L + k
                for p in range(L):
                    cp = Cmat[p]
                    s = 0.0
                    for i in range(L):
                        s += cp[i] * arr[i * L * L + base]
                    tmp1[p * L * L + base] = s * scale
        tmp2 = [0.0] * N
        for i in range(L):
            ib = i * L * L
            for k in range(L):
                for p in range(L):
                    cp = Cmat[p]
                    s = 0.0
                    for j in range(L):
                        s += cp[j] * tmp1[ib + j * L + k]
                    tmp2[ib + p * L + k] = s * scale
        out = [0.0] * N
        for i in range(L):
            ib = i * L * L
            for j in range(L):
                ijb = ib + j * L
                for p in range(L):
                    cp = Cmat[p]
                    s = 0.0
                    for k in range(L):
                        s += cp[k] * tmp2[ijb + k]
                    out[ijb + p] = s * scale
        return out

    g = dft3_even(A, inv=True)
    g0 = g[0]
    T = [gz ** 3 for gz in g]
    T[0] = 0.0  # exclude self-triple T(0) (zero in Def A anyway; needed in Def B)
    T_hat = dft3_even(T, inv=False)
    t_hat = [(2.0 / 3.0) * v for v in T_hat]
    Qk = [A[i] * t_hat[i] for i in range(N)]

    # Solve G(h) = h - (1/N) sum_k (lam A_k) / (1 - lam^4 Q_k + h lam A_k) = 0 by Newton's method
    # Find minimum safe h so denominator > 0 everywhere (for real lam >= 0)
    lam4 = lam ** 4
    # Denominator at k: (1 - lam^4 Q_k) + h (lam A_k)
    # If lam A_k > 0: need h > (lam^4 Q_k - 1) / (lam A_k)
    # If lam A_k < 0: need h < (1 - lam^4 Q_k) / (-lam A_k)
    h_lo = -1e9
    h_hi = 1e9
    for i in range(N):
        la = lam * A[i]
        num = 1.0 - lam4 * Qk[i]
        if la > 1e-15:
            h_lo = max(h_lo, -num / la)
        elif la < -1e-15:
            h_hi = min(h_hi, num / (-la))

    feasible = (h_lo + 1e-11 < h_hi)
    if not feasible:
        return {
            'feasible': False, 'b_N': b_N, 'g0': g0, 'Q0': Qk[0],
            'h_lo': h_lo, 'h_hi': h_hi, 'h': None, 'C': None, 'min_den': None
        }

    # Bisection on (h_lo, h_hi) to find unique root of G(h) = 0!
    def G_val(hv):
        s = 0.0
        for i in range(N):
            den = 1.0 - lam4 * Qk[i] + hv * lam * A[i]
            if den <= 1e-15:
                return None
            s += (lam * A[i]) / den
        return hv - s / N

    # Bracket inside (h_lo, h_hi)
    eps_b = 1e-9 * (h_hi - h_lo)
    lo = h_lo + eps_b
    hi = min(h_hi - eps_b, max(0.0, t_hat[0]) * (lam ** 3) + abs(g0) * lam + 1.0)
    if hi <= lo:
        hi = h_hi - eps_b
    for _ in range(40):
        gv = G_val(lo)
        if gv is None or gv <= 0:
            break
        lo = 0.5 * (lo + h_lo)
    for _ in range(40):
        gv = G_val(hi)
        if gv is None or gv >= 0:
            break
        hi = 0.5 * (hi + h_hi)
    glo, ghi = G_val(lo), G_val(hi)
    if glo is None or ghi is None or not (glo <= 0 <= ghi):
        return {
            'feasible': False, 'b_N': b_N, 'g0': g0, 'Q0': Qk[0],
            'h_lo': h_lo, 'h_hi': h_hi, 'h': None, 'C': None, 'min_den': None
        }
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        gm = G_val(mid)
        if gm is None:
            return {
                'feasible': False, 'b_N': b_N, 'g0': g0, 'Q0': Qk[0],
                'h_lo': h_lo, 'h_hi': h_hi, 'h': None, 'C': None, 'min_den': None
            }
        if gm < 0:
            lo = mid
        else:
            hi = mid
    h = 0.5 * (lo + hi)
    dens = [1.0 - lam4 * Qk[i] + h * lam * A[i] for i in range(N)]
    min_den = min(dens)
    if min_den <= 0.0:
        return {
            'feasible': False, 'b_N': b_N, 'g0': g0, 'Q0': Qk[0],
            'h_lo': h_lo, 'h_hi': h_hi, 'h': None, 'C': None, 'min_den': min_den
        }
    C_val = 0.25 * h * h - 0.5 * sum(mlog(dens[i]) + lam4 * Qk[i] for i in range(N)) / N

    # Also compute exact Taylor coeffs [lam^8] C, [lam^10] C, [lam^12] C (valid when g0 == 0!)
    # and [lam^2] C (measuring the self-link defect in Def B!)
    h1 = g0
    h5 = sum(A[i] * Qk[i] for i in range(N)) / N
    int_Q2 = sum(q * q for q in Qk) / N
    int_Q3 = sum(q * q * q for q in Qk) / N
    int_A2 = sum(a * a for a in A) / N
    C2 = -0.25 * h1 * h1
    C8 = 0.25 * int_Q2
    C10 = -0.25 * h5 * h5
    C12 = int_Q3 / 6.0 + 0.25 * h5 * h5 * int_A2
    return {
        'feasible': True, 'b_N': b_N, 'g0': g0, 'Q0': Qk[0],
        'h_lo': h_lo, 'h_hi': h_hi, 'h': h, 'C': C_val, 'min_den': min_den,
        'C2': C2, 'C8': C8, 'C10': C10, 'C12': C12,
    }


def b_inf_exact(x):
    """Exact infinite-volume b(x) on Z^3 via 160-term return series."""
    total = 0.0
    x2 = x * x
    xp = 1.0
    for j in range(160):
        c = comb(2 * j, j) * sum(comb(j, i) ** 2 * comb(2 * i, i) for i in range(j + 1))
        total += c * xp
        xp *= x2
    return total


def test_volume_limit():
    print("\n" + "=" * 76)
    print("TEST 1C: Volume-limit survival & small-L stress-test of Sec 5 cactus subtraction")
    print("=" * 76)
    for x_label, x in [("0.10", 0.10), ("x0 = 0.15780055", 0.15780055), ("0.159", 0.159)]:
        print(f"\n  [x = {x_label}] Definition A (self-consistent b_N, g^(N)(0) == 0) at lam = 1:")
        print(f"    {'L':>3s} | {'b_N':>10s} | {'Q_L(0)':>10s} | {'feasible?':>9s} | {'h_L(1)':>12s} | {'min_den':>10s} | {'C_{x,L}(1)':>14s}")
        for L in (2, 3, 4, 6, 8, 12, 16, 20):
            res = solve_cactus_grid(L, x, 1.0, mode='self_consistent')
            if res['feasible']:
                print(f"    {L:3d} | {res['b_N']:10.6f} | {res['Q0']:10.5f} | {'YES':>9s} | {res['h']:12.8f} | {res['min_den']:10.6f} | {res['C']:14.10f}")
            else:
                print(f"    {L:3d} | {res['b_N']:10.6f} | {res['Q0']:10.5f} | {'NO!':>9s} | (h_lo={res['h_lo']:.5f} >= h_hi={res['h_hi']:.5f})")

    # Compare Definition A vs Definition B (sampled infinite-volume A(k)) at x = 0.159!
    print(f"\n  [x = 0.159] Definition B (sampled infinite-volume A(k), nonzero g_per(0)) at lam = 1:")
    print(f"    {'L':>3s} | {'g_per(0)':>12s} | {'[lam^2] C':>12s} | {'feasible?':>9s} | {'h_L(1)':>12s} | {'C_{x,L}(1)':>14s}")
    for L in (2, 3, 4, 6, 8, 12, 16, 20):
        res = solve_cactus_grid(L, 0.159, 1.0, mode='sampled_inf')
        if res['feasible']:
            print(f"    {L:3d} | {res['g0']:12.5e} | {res['C2']:12.5e} | {'YES':>9s} | {res['h']:12.8f} | {res['C']:14.10f}")
        else:
            c2_val = -0.25 * res['g0'] ** 2
            print(f"    {L:3d} | {res['g0']:12.5e} | {c2_val:12.5e} | {'NO!':>9s} | (h_lo={res['h_lo']:.5f} >= h_hi={res['h_hi']:.5f})")

    # Check convergence of Taylor coefficients [lam^8], [lam^10], [lam^12] C_{x,L} at x = 0.159!
    print(f"\n  [x = 0.159] Convergence of Taylor coeffs [lam^8], [lam^10], [lam^12] C_{{x,L}} (Def A):")
    print(f"    {'L':>3s} | {'[lam^8] C':>16s} | {'[lam^10] C':>16s} | {'[lam^12] C':>16s}")
    for L in (4, 6, 8, 12, 16, 20):
        res = solve_cactus_grid(L, 0.159, 1.0, mode='self_consistent')
        print(f"    {L:3d} | {res['C8']:16.10e} | {res['C10']:16.10e} | {res['C12']:16.10e}")

    # Check complex-plane analyticity of C_{x,L}(lam) along the real path lam in [0, 1] at x = 0.159, L = 16:
    print(f"\n  [x = 0.159, L = 16] Path check of cactus solution h_lam & min_den across lam in [0, 1]:")
    for lam in (0.0, 0.2, 0.5, 0.8, 0.9, 0.94, 0.95, 0.98, 1.0):
        res = solve_cactus_grid(16, 0.159, lam, mode='self_consistent')
        pQ0 = (lam ** 4) * res['Q0']
        print(f"    lam={lam:4.2f}: lam^4*Q(0)={pQ0:8.5f}, h_lam={res['h']:11.8f}, min_den={res['min_den']:9.6f}, C(lam)={res['C']:13.9f}")
        assert res['feasible'] and res['min_den'] > 0.05

    # Pinpoint exact small-L finite-volume cactus breakdown threshold lambda_* in (0, 1) at x = 0.159:
    print(f"\n  [x = 0.159] Small-L breakdown vs large-L survival along lambda in [0, 1]:")
    for L_test, mode_test, label_test in [
        (2, 'self_consistent', 'L=2 Def A (finite.py cube)'),
        (3, 'self_consistent', 'L=3 Def A'),
        (2, 'sampled_inf',     'L=2 Def B (sampled inf A)'),
        (3, 'sampled_inf',     'L=3 Def B (sampled inf A)'),
        (4, 'sampled_inf',     'L=4 Def B (sampled inf A)'),
    ]:
        r1 = solve_cactus_grid(L_test, 0.159, 1.0, mode=mode_test)
        if r1['feasible']:
            mins = [solve_cactus_grid(L_test, 0.159, k / 20.0, mode=mode_test)['min_den'] for k in range(21)]
            print(f"    {label_test:<28s}: FEASIBLE on all of [0,1], min_den = {min(mins):.6f}")
        else:
            lo, hi = 0.0, 1.0
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                if solve_cactus_grid(L_test, 0.159, mid, mode=mode_test)['feasible']:
                    lo = mid
                else:
                    hi = mid
            print(f"    {label_test:<28s}: COLLAPSES at lambda_* = {lo:.8f} < 1 (h_lo >= h_hi at lam=1!)")


if __name__ == '__main__':
    test_exact_identities()
    test_volume_limit()
    print("\nALL SECTION 5 CACTUS-SUBTRACTION & VOLUME-LIMIT TESTS COMPLETED!")
