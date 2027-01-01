"""Independent exact rational analysis of Task 3:
Single-vertex / single-site residual block resummation & 3D cubic Ising pressure.

Computes and verifies:
1. Exact algebraic check on a 3-site star S = {0, 1, 2} (zero direct coupling
   between 1 and 2, unequal J_{01}, J_{02}, g_{01}, g_{02}) that the
   2-variable boundary factorization in (v_o, xi_o) reproduces eq:recenter
   IDENTICALLY through order u^8, and demonstrates explicitly that the
   petal amplitude K_z(v_o, xi_o) generates infinitely many independent
   boundary moments (no closure into finitely many scalar boundary values).
2. Exact 3D simple cubic lattice Green function g(z), cactus self-energy h(x),
   cactus sum C(x), dressed kernel J(z), and exact t = tanh(K) expansions
   through degree t^10 for:
     (a) Gaussian background alone
     (b) Gaussian + Theorem 8 cactus C
     (c) Gaussian + C + 1-site residual w_tilde_1
     (d) Gaussian + C + all 1- and 2-site residuals (|S| <= 2)
     (e) Gaussian + C + |S| <= 2 + all 1-site-attached 2-site-petal stars
         (every connected residual graph whose site-interaction graph is a
          star of 2-site blocks meeting at a single cut-site o)
     (f) Plus doubled-link polygons B (corrected for 2-site overlap)
3. Exact decomposition of the FIRST OMITTED COEFFICIENT at t^8 against the
   known 3D cubic Ising pressure (3 t^4 + 22 t^6 + 375/2 t^8 + 1980 t^10):
   identifies every single omitted diagram topology and its exact rational weight!

Standard library only (fractions.Fraction).
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


# ---------------------------------------------------------------------------
# Formal power series utilities over Q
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

def poly_pow(a, p, N):
    res = [Q(1)] + [Q(0)] * N
    base = a[:]
    e = p
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, N)
        e >>= 1
        if e:
            base = poly_mul(base, base, N)
    return res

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

def poly_compose(f, g, N):
    """Compute f(g(u)) mod u^{N+1}, requiring g[0] == 0."""
    assert g[0] == 0
    out = [Q(0)] * (N + 1)
    gp = [Q(1)] + [Q(0)] * N
    for k in range(N + 1):
        fk = f[k]
        if fk:
            for i in range(N + 1):
                out[i] += fk * gp[i]
        if k < N:
            gp = poly_mul(gp, g, N)
    return out

def poly_revert(g, N):
    """Invert y = g(x) = g[1]*x + g[2]*x^2 + ... to x = g^{-1}(y) mod y^{N+1}."""
    assert g[0] == 0 and g[1] != 0
    inv = [Q(0)] * (N + 1)
    inv[1] = Q(1) / g[1]
    for k in range(2, N + 1):
        comp = poly_compose(g, inv, k)
        inv[k] = -comp[k] / g[1]
    return inv


# ---------------------------------------------------------------------------
# PART 1: Verify the (v_o, xi_o) single-site star factorization identity
# ---------------------------------------------------------------------------

def test_star_factorization():
    print("=" * 72)
    print("PART 1: Exact (v_o, xi_o) boundary factorization for a 3-site star")
    print("=" * 72)
    # Star S = {0, 1, 2} with center o=0 and leaves z=1, 2 (J_{12} = g_{12} = 0).
    # Keep J_{01}, J_{02}, g_{01}, g_{02}, h all distinct & nonzero!
    h = Q(1, 5)
    j1, j2 = Q(1, 3), Q(-1, 2)
    g1, g2 = Q(1, 4), Q(2, 5)
    b1, b2 = Q(2, 3) * g1**3, Q(2, 3) * g2**3
    N = 8

    # Method A: Direct eq:recenter on the 3x3 star matrix (via test_section9_exact logic)
    from test_section9_exact import recenter_general
    J_star = [
        [h,  j1, j2],
        [j1, h,  Q(0)],
        [j2, Q(0), h],
    ]
    g_star = [
        [Q(0), g1,   g2],
        [g1,   Q(0), Q(0)],
        [g2,   Q(0), Q(0)],
    ]
    L_direct = recenter_general(J_star, g_star, N)

    # Method B: Explicit (v_o, xi_o) factorization!
    # For each spin choice (sig0, sig1, sig2) in {+-1}^3 (fix sig0 = +1):
    # Wait: the integral over (v_o, xi_o) of
    #   exp(i xi_o v_o - (h/2) xi_o^2 - ((1-h)/2) v_o^2 + sig0 v_o)
    #   * prod_{z=1,2} K_z(v_o, xi_o; sig_z)
    # is a 2x2 Gaussian integral in (v_o, xi_o)!
    # Let's compute that 2x2 Gaussian integral explicitly for each (sig1, sig2)
    # WITHOUT forming the 3x3 matrix I + J_S B_S!
    # Note scaling J -> u J, g -> u g, h -> u h, b -> u^3 b, Delta1 = 1 + u h - u^2 h^2.
    Delta1 = [Q(1), h, -h*h] + [Q(0)] * (N - 2)
    invD1 = poly_inv(Delta1, N)

    # Build 2x2 symmetric precision matrix P(u) on (v_o, i*xi_o) = (v_o, w_o):
    # Using w_o = i * xi_o avoids imaginary numbers completely!
    # Bare exponent at center o:
    #   w_o v_o + (u h / 2) w_o^2 - ((1 - u h)/2) v_o^2 + sig0 v_o
    # Each leaf z contributes (inside the exponent for fixed sig_z):
    #   - log(Delta1)/2 - (u h)^2/4 + (u h)/(2 Delta1) + (2/3) u^4 g_z^4
    #   + (u h * (u^3 b_z)^2 / (2 Delta1)) v_o^2
    #   + (u^3 b_z * u j_z / Delta1) v_o w_o
    #   - ((1 - u h) * (u j_z)^2 / (2 Delta1)) w_o^2
    #   - sig_z * ( (u h * u^3 b_z / Delta1) v_o + (u j_z / Delta1) w_o )
    # Wait: check signs!
    #   - (1/2) (v_o, w_o) Q_mat (v_o, w_o)^T + (lin_v, lin_w) . (v_o, w_o)
    # For real integration in (v_o, xi_o), w_o = i xi_o has Jacobian -i,
    # and integral exp(-(1/2)(a v^2 + 2 c v (i xi) + d (i xi)^2) + p v + q (i xi)) dv dxi / (2 pi)
    # = det([[a, -i c], [-i c, -d]])^{-1/2} exp((1/2) (p, i q) [[a, -i c], [-i c, -d]]^{-1} (p, i q)^T)
    # Wait: simplify! det([[a, -ic], [-ic, -d]]) = -a d + c^2!
    # Wait: at u=0: bare exponent is + i xi v - (1/2) v^2 = -(1/2)(1 v^2 - 2 v w + 0 w^2),
    # so a = 1, c = -1, d = 0 -> -a d + c^2 = +1!
    # And the inverse gives exponent: (1/2) * ( -d p^2 - 2 c p q + a q^2 ) / (-a d + c^2)!
    # Check at u=0 (a=1, c=-1, d=0, p=sig0, q=0): exponent = 0!
    # Check at small h (a=1-h, c=-1, d=-h, p=sig0, q=0):
    #   det = (1-h)h + 1 = 1 + h - h^2, exponent = (1/2)(h sig0^2)/(1+h-h^2)! EXACT!

    # Assemble a(u), c(u), d(u) summing bare + leaf 1 + leaf 2:
    a = [Q(1), -h] + [Q(0)] * (N - 1)
    c = [Q(-1)] + [Q(0)] * N
    d = [Q(0), -h] + [Q(0)] * (N - 1)

    one_minus_uh = [Q(1), -h] + [Q(0)] * (N - 1)
    uh = [Q(0), h] + [Q(0)] * (N - 1)

    leaves = [(j1, g1, b1), (j2, g2, b2)]
    p_leaf = []
    q_leaf = []
    for jz, gz, bz in leaves:
        uj = [Q(0), jz] + [Q(0)] * (N - 1)
        ub = [Q(0), Q(0), Q(0), bz] + [Q(0)] * (N - 3)
        # a -= u h * (u^3 b)^2 / Delta1
        a = poly_sub(a, poly_mul(poly_mul(uh, poly_mul(ub, ub, N), N), invD1, N))
        # c -= u^3 b * u j / Delta1
        c = poly_sub(c, poly_mul(poly_mul(ub, uj, N), invD1, N))
        # d += (1 - u h) * (u j)^2 / Delta1
        d = poly_add(d, poly_mul(poly_mul(one_minus_uh, poly_mul(uj, uj, N), N), invD1, N))
        # linear coeff multiplying (-sig_z):
        p_leaf.append(poly_mul(poly_mul(uh, ub, N), invD1, N))
        q_leaf.append(poly_mul(uj, invD1, N))

    # det_2x2 = c^2 - a*d
    det2 = poly_sub(poly_mul(c, c, N), poly_mul(a, d, N))
    assert det2[0] == 1
    inv_det2 = poly_inv(det2, N)

    # Spin sum over sig1, sig2 in {+-1} (with sig0 = +1 fixed by Z_2 symmetry)
    Z_star = [Q(0)] * (N + 1)
    for s1, s2 in product((1, -1), repeat=2):
        # p = 1 - s1 * p_leaf[0] - s2 * p_leaf[1]
        p = [Q(1)] + [Q(0)] * N
        q = [Q(0)] * (N + 1)
        for s, pl, ql in ((s1, p_leaf[0], q_leaf[0]), (s2, p_leaf[1], q_leaf[1])):
            for k in range(N + 1):
                p[k] -= s * pl[k]
                q[k] -= s * ql[k]
        # exponent = (1/2) * (-d*p^2 + 2*c*p*q - a*q^2) / det2
        num = poly_sub(
            poly_sub(
                [Q(2) * x for x in poly_mul(c, poly_mul(p, q, N), N)],
                poly_mul(d, poly_mul(p, p, N), N)
            ),
            poly_mul(a, poly_mul(q, q, N), N)
        )
        # Wait: at u=0, p[0]=1, q[0]=0, d[0]=0 -> num[0]=0!
        ex = [x / 2 for x in poly_mul(num, inv_det2, N)]
        assert ex[0] == 0
        ep = poly_exp(ex, N)
        for k in range(N + 1):
            Z_star[k] += ep[k] / 4

    logZ_star = poly_log(Z_star, N)
    # Total L_factorized:
    #   bare: -(u h)^2 / 4 - (1/2) log(det2)
    #   each leaf (2 leaves): -(u h)^2 / 4 + (u h)/(2 Delta1) - (1/2) log(Delta1) + (2/3) u^4 g_z^4
    logD1 = poly_log(Delta1, N)
    logDet2 = poly_log(det2, N)
    uh_over_2D1 = [x / 2 for x in poly_mul(uh, invD1, N)]

    L_fact = [Q(0)] * (N + 1)
    L_fact[2] -= Q(3, 4) * h * h
    L_fact[4] += Q(2, 3) * (g1**4 + g2**4)
    for k in range(N + 1):
        L_fact[k] += logZ_star[k] - logDet2[k] / 2 + 2 * (uh_over_2D1[k] - logD1[k] / 2)

    for k in range(1, N + 1):
        diff = L_fact[k] - L_direct[k]
        print(f"  u^{k}: L_direct={L_direct[k]}, L_factorized={L_fact[k]}, diff={diff}")
        assert diff == 0, f"Factorization mismatch at u^{k}: {diff}"
    print("PASS: Exact (v_o, xi_o) star factorization matches eq:recenter IDENTICALLY through u^8!")

    # Compute the exact 3-site star subset difference w_tilde_{0,1,2} = L(0,1,2) - L(0,1) - L(0,2) + L(0)!
    # Notice: for a star (J_{12} = g_{12} = 0), L(1,2) = L(1) + L(2), so
    # w_tilde_{0,1,2} = L(0,1,2) - L(0,1) - L(0,2) - (L(1)+L(2)) + L(0) + L(1) + L(2)
    #                 = L(0,1,2) - L(0,1) - L(0,2) + L(0)!
    L_0 = recenter_general([[h]], [[Q(0)]], N)
    L_01 = recenter_general([[h, j1], [j1, h]], [[Q(0), g1], [g1, Q(0)]], N)
    L_02 = recenter_general([[h, j2], [j2, h]], [[Q(0), g2], [g2, Q(0)]], N)
    w_star = [L_direct[k] - L_01[k] - L_02[k] + L_0[k] for k in range(N + 1)]
    print(f"  Star-only 3-site contribution w_tilde_{{0,1,2}} (u^1..u^8): {w_star[1:]}")
    # Check leading term at h=0: should start at u^8 (1 octic at 0 joined by 4 links to 1 and 4 links to 2)!
    # Wait: with h != 0, lower orders appear because of loops on higher-valence vertices at 0!
    # Check at h=0!
    J_star0 = [[Q(0), j1, j2], [j1, Q(0), Q(0)], [j2, Q(0), Q(0)]]
    L0_d = recenter_general(J_star0, g_star, N)
    L0_01 = recenter_general([[Q(0), j1], [j1, Q(0)]], [[Q(0), g1], [g1, Q(0)]], N)
    L0_02 = recenter_general([[Q(0), j2], [j2, Q(0)]], [[Q(0), g2], [g2, Q(0)]], N)
    w_star0 = [L0_d[k] - L0_01[k] - L0_02[k] for k in range(N + 1)]
    # Expected u^8 at h=0:
    # (1) 1 octic at 0, 2 quartics at 1 and 2, 4 links each:
    #     kappa_8 * kappa_4^2 / (4! 4!) * (j1^4 - 4 g1^3 (j1-g1)) * (j2^4 - 4 g2^3 (j2-g2))?
    #     WAIT: between an OCTIC at 0 and a QUARTIC at 1, bare triples are NOT forbidden!
    #     So it's just kappa_8 * kappa_4^2 / (4! 4!) * j1^4 * j2^4 = (-272)*4 / 576 * j1^4 * j2^4
    #     = -17/9 * j1^4 * j2^4!!
    #     WAIT: ALSO 2 quartics at 1 and 2? No, can't have 3 links from a quartic at 0 to 1 and 3 to 2!
    #     WAIT: what about TWO quartics at 0 (no, disconnected without edge between them at h=0!)
    #     What about 1 octic at 0 with 4 links to 1 and 4 links to 2 -> -17/9 * j1^4 * j2^4!
    #     WAIT: what about a triple subtraction on (0,1) + triple subtraction on (0,2)? No, that's two
    #     separate pairs of quartics (coincident at 0), disconnected at h=0!
    # Expected u^8 at h=0 for a 3-site star {0, 1, 2} (J_12 = g_12 = 0):
    # (1) 1 octic at 0, 2 quartics at 1 and 2 (4 links each):
    #       (kappa_8 * kappa_4^2 / (4! 4!)) * j1^4 * j2^4 = (-17/9) j1^4 j2^4
    # (2) 2 coincident quartics at 0, 1 quartic at 1, 1 quartic at 2:
    #     - doubled 4-cycle (2,2,2,2): +(1/2) j1^4 j2^4
    #     - dressed (3,1,3,1) 4-cycle (excluding bare triples):
    #       +(4/9) (j1^3 - g1^3) (j2^3 - g2^3) j1 j2
    expected_u8 = (
        Q(-17, 9) * (j1**4) * (j2**4)
        + Q(1, 2) * (j1**4) * (j2**4)
        + Q(4, 9) * (j1**3 - g1**3) * (j2**3 - g2**3) * j1 * j2
    )
    print(f"  At h=0, star w_tilde_{{0,1,2}} (u^1..u^8): {w_star0[1:]}")
    print(f"  Expected u^8 (octic star + coinc. dbl 4-cyc + coinc. dressed (3,1,3,1)) = {expected_u8}")
    assert w_star0[8] == expected_u8
    print("  EXACT MATCH at h=0: site-star sums octic star (-17/9), coincident doubled")
    print("  4-cycle (+1/2), and coincident dressed (3,1,3,1) cycle (+4/9) simultaneously!")


# ---------------------------------------------------------------------------
# PART 2: Exact 3D Simple Cubic Lattice Series through degree 10 in x and t
# ---------------------------------------------------------------------------

def cubic_walks(max_len):
    """Exact simple random walk counts W[n][(x,y,z)] on Z^3 for n=0..max_len."""
    W = [{(0, 0, 0): 1}]
    dirs = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
    for _ in range(max_len):
        prev = W[-1]
        nxt = defaultdict(int)
        for (x, y, z), cnt in prev.items():
            for dx, dy, dz in dirs:
                nxt[(x + dx, y + dy, z + dz)] += cnt
        W.append(dict(nxt))
    return W


def test_cubic_pressure_reductions():
    print("\n" + "=" * 72)
    print("PART 2: Exact 3D cubic Ising pressure & first omitted coefficients (through t^10)")
    print("=" * 72)
    N = 10
    W = cubic_walks(N)

    # b(x) = sum_{n=0}^N W[n][(0,0,0)] x^n
    b_x = [Q(W[n].get((0, 0, 0), 0)) for n in range(N + 1)]
    inv_b = poly_inv(b_x, N)

    # Collect all sites z reached within N steps, and compute g(z) = R(z)/b(x) - delta_{z,0}
    all_sites = set()
    for n in range(N + 1):
        all_sites.update(W[n].keys())
    all_sites.discard((0, 0, 0))

    g_site = {}
    for z in all_sites:
        Rz = [Q(W[n].get(z, 0)) for n in range(N + 1)]
        gz = poly_mul(Rz, inv_b, N)
        if any(gz):
            g_site[z] = gz

    # Compute exact mapping x <-> t = tanh(K), where K = x * b(x):
    # t(K) = tanh(K) = K - K^3/3 + 2K^5/15 - 17K^7/315 + 62K^9/2835 - ...
    # Compute tanh(K) directly from (exp(2K)-1)/(exp(2K)+1)!
    twoK = [Q(0), Q(2)] + [Q(0)] * (N - 1)
    e2K = poly_exp(twoK, N)
    num_t = [e2K[k] - (Q(1) if k == 0 else Q(0)) for k in range(N + 1)]
    den_t = [e2K[k] + (Q(1) if k == 0 else Q(0)) for k in range(N + 1)]
    tanh_K = poly_mul(num_t, poly_inv(den_t, N), N)

    # K(x) = x * b(x)
    K_x = [Q(0)] + b_x[:N]
    t_of_x = poly_compose(tanh_K, K_x, N)
    x_of_t = poly_revert(t_of_x, N)
    K_of_t = poly_compose(K_x, x_of_t, N)

    # Known exact 3D simple cubic Ising high-T pressure:
    # P(K, 0) - log 2 - 3 log cosh K = 3 t^4 + 22 t^6 + (375/2) t^8 + 1980 t^10 + ...
    exact_cubic_t = {4: Q(3), 6: Q(22), 8: Q(375, 2), 10: Q(1980)}

    # Compute 3 log cosh K as a series in t (via log cosh K = -(1/2) log(1 - t^2)):
    one_minus_t2 = [Q(1), Q(0), Q(-1)] + [Q(0)] * (N - 2)
    three_log_cosh_t = [Q(-3, 2) * x for x in poly_log(one_minus_t2, N)]

    # (a) Gaussian background:
    #     P_gauss(x) - log 2 = (b - 1 - log b - int log(1 - x a(k)) dk) / 2
    #     Note: -int log(1 - x a(k)) dk = sum_{n>=1} (W[n][0] / n) x^n!
    log_b = poly_log(b_x, N)
    minus_int_log = [Q(0)] + [Q(W[n].get((0, 0, 0), 0), n) for n in range(1, N + 1)]
    P_gauss_x = [Q(0)] * (N + 1)
    for k in range(1, N + 1):
        P_gauss_x[k] = (b_x[k] - log_b[k] + minus_int_log[k]) / 2
    P_gauss_t = poly_sub(poly_compose(P_gauss_x, x_of_t, N), three_log_cosh_t)

    # (b) Compute exact T(z) = g(z)^3, Q = (2/3) g * T, cactus h(x), C(x), and J(z) through x^10!
    # Wait: T(z) = g(z)^3 starts at order 3*|z|!
    # For N = 10, only sites with 3*|z| <= 10 (i.e. |z| <= 3) have nonzero T(z)!
    T_site = {}
    for z, gz in g_site.items():
        if abs(z[0]) + abs(z[1]) + abs(z[2]) <= N // 3:
            Tz = poly_pow(gz, 3, N)
            if any(Tz):
                T_site[z] = Tz

    # Convolution helper on Z^3 for truncated series
    def convolve(A_dict, B_dict, max_deg):
        out = defaultdict(lambda: [Q(0)] * (max_deg + 1))
        for za, pa in A_dict.items():
            # first nonzero degree of pa
            da = next((k for k in range(max_deg + 1) if pa[k]), None)
            if da is None:
                continue
            for zb, pb in B_dict.items():
                db = next((k for k in range(max_deg + 1) if pb[k]), None)
                if db is None or da + db > max_deg:
                    continue
                zc = (za[0] + zb[0], za[1] + zb[1], za[2] + zb[2])
                prod_ab = poly_mul(pa, pb, max_deg)
                dest = out[zc]
                for k in range(da + db, max_deg + 1):
                    dest[k] += prod_ab[k]
        return {z: p for z, p in out.items() if any(p)}

    # Q = (2/3) g * T (starts at order 4!)
    g_T = convolve(g_site, T_site, N)
    Q_site = {z: [Q(2, 3) * c for c in p] for z, p in g_T.items()}
    # Check Q_0 = (2/3) sum_z g(z)^4!
    Q_0 = Q_site.get((0, 0, 0), [Q(0)] * (N + 1))

    # Q^2 = Q * Q (starts at order 8!), Q^3 starts at order 12 (> 10)!
    Q2_site = convolve(Q_site, Q_site, N)

    # Alternating rings: A_ring = sum_{r>=2} (1/(2r)) (Q^{*r})(0)
    # Through order 10, ONLY r=2 contributes!
    A_ring_x = [c / 4 for c in Q2_site.get((0, 0, 0), [Q(0)] * (N + 1))]

    # H = g + g*Q + g*Q^2 + ... (through order 10, g*Q starts at 5, g*Q^2 starts at 9!)
    gQ_site = convolve(g_site, Q_site, N)
    gQ2_site = convolve(g_site, Q2_site, N)
    H_site = defaultdict(lambda: [Q(0)] * (N + 1))
    for d in (g_site, gQ_site, gQ2_site):
        for z, p in d.items():
            H_site[z] = poly_add(H_site[z], p)
    H_site = {z: p for z, p in H_site.items() if any(p)}

    # Cactus equation: h = H(0) - h (H*H)(0) + h^2 (H*H*H)(0) - ...
    # Note H(0) = gQ(0) + gQ^2(0) starts at order x^5? Wait: on bipartite Z^3,
    # g(z) has parity |z| mod 2, T(z) = g(z)^3 has parity |z| mod 2, so Q = (2/3)g*T has EVEN parity!
    # Therefore g*Q at z=0 has ODD parity -> ZERO!! Wait: CHECK THAT!!
    # Wait: g(z) only has powers x^{|z| + 2m}! So g(z)^3 has parity |z| mod 2!
    # Convolving g(z) and g(z)^3 gives (g*T)(w) with parity |w| mod 2!
    # Convolving g with Q again gives H(0) with parity 0 mod 2?!
    # WAIT: g(z) has parity |z| mod 2, so g(z)*T(z) at w=0 has z+(-z)=0 -> parity 2|z|=0 (EVEN)!
    # Convolving g(u) with Q(-u): g has parity |u|, Q has parity |-u| = |u| -> EVEN!
    # Wait: Q(z) at |z|=1 is 0 (because Q = g*T has even parity: |u| + |z-u| = |z| mod 2 -> WAIT:
    # if |z|=1, |u| + |z-u| is ODD, so Q(z) is ODD at |z|=1 and EVEN at |z|=0!!).
    # So g*Q at z=0 has |u| + |u| = EVEN -> starts at x^6! (e.g. |u|=1: g(u) ~ x, Q(-u) ~ x^5 -> x^6!)
    H0 = H_site.get((0, 0, 0), [Q(0)] * (N + 1))
    print(f"  H(0) in x (x^1..x^10): {H0[1:]}")
    # Since H(0) starts at x^6, h(x) starts at x^6!
    # Check h*(H*H)(0): h starts at x^6, (H*H)(0) starts at x^2 -> starts at x^8!
    # Check h^2*(H^3)(0): starts at x^12 (> 10)!
    HH0 = [Q(0)] * (N + 1)
    for z, p in H_site.items():
        # H(-z) = H(z)
        p2 = poly_mul(p, p, N)
        HH0 = poly_add(HH0, p2)
    # Solve h = H0 - h * HH0 through x^10:
    h_x = [Q(0)] * (N + 1)
    for k in range(1, N + 1):
        val = H0[k]
        for a in range(1, k):
            val -= h_x[a] * HH0[k - a]
        h_x[k] = val
    print(f"  Cactus h(x) in x (x^1..x^10): {h_x[1:]}")

    # Cactus C(x) = A_ring(x) + h^2/4 - (1/2) int log(1 + h H)
    #             = A_ring(x) + h^2/4 - (1/2)(h H(0) - h^2 (H*H)(0)/2 + ...)
    # Wait: through x^10, h starts at x^6 so h^2 starts at x^12 (> 10)!
    # ONLY A_ring(x) - (1/2) h(x) H(0)??? WAIT: h(x) H(0) ALSO starts at x^{12}!!
    # Check Theorem 8: C = A_ring + C_cacti, where C_cacti = u h^2/4 - (1/2) int log(1 + h H):
    # At linear order in h: -(1/2) h H(0) starts at x^{12}!
    # Wait: check 1-vertex cactus (1 quartic vertex with 2 loops, weight -H(0)^2/4):
    #   H(0) starts at x^6 -> H(0)^2 starts at x^{12}!!
    # YES!! On bipartite Z^3, H(0) starts at x^6, so decorated quartic cacti START AT x^{12}!!
    # While alternating rings A_ring START AT x^8!
    C_cacti_x = [Q(0)] * (N + 1)
    # Compute properly anyway: h^2/4 - (1/2)(h*H0 - h^2*HH0/2) (exact through x^10 since h starts at x^6)
    h2_x = poly_mul(h_x, h_x, N)
    hH0_x = poly_mul(h_x, H0, N)
    C_x = [A_ring_x[k] + h2_x[k] / 4 - hH0_x[k] / 2 for k in range(N + 1)]
    print(f"  Alternating rings A_ring(x) (x^1..x^10): {A_ring_x[1:]}")
    print(f"  Total cactus C(x)           (x^1..x^10): {C_x[1:]}")

    # Dressed propagator J(z) = H(z) - h * (H*H)(z) + ... (through x^10)
    # Note: h starts at x^6, so h * (H*H)(z) starts at x^{6 + |z|} (only |z| <= 4 can be nonzero <= 10!)
    HH_site = convolve(H_site, H_site, 4)  # only need degree <= 4 since multiplied by h (order >= 6)
    J_site = {}
    all_J_keys = set(H_site.keys()) | set(HH_site.keys())
    for z in all_J_keys:
        p = H_site.get(z, [Q(0)] * (N + 1))[:]
        if z in HH_site:
            hh_pad = HH_site[z] + [Q(0)] * (N - 4)
            sub = poly_mul(h_x, hh_pad, N)
            p = poly_sub(p, sub)
        if any(p):
            J_site[z] = p
    assert J_site.get((0, 0, 0), [Q(0)] * (N + 1)) == h_x

    # (c) 1-site residual L({0}) = -h^2/4 - (1/2) log(1 + h - h^2) + h / (2(1 + h - h^2))
    #     Since h starts at x^6, L({0}) starts at h^3 ~ x^{18}! Let's verify!
    Delta1_x = [Q(1) if k == 0 else (h_x[k] - h2_x[k]) for k in range(N + 1)]
    L1_x = poly_add(
        [-c / 4 for c in h2_x],
        poly_sub([c / 2 for c in poly_mul(h_x, poly_inv(Delta1_x, N), N)],
                 [c / 2 for c in poly_log(Delta1_x, N)])
    )
    print(f"  1-site residual L({{0}}) (x^1..x^10): {L1_x[1:]}  (starts at h^3 ~ x^18!)")

    # (d) ALL 2-site residuals: (1/2) sum_{z != 0} w_tilde_{0, z} = (1/2) sum_{z != 0} (L({0,z}) - 2 L({0}))
    #     Compute exact L({0, z}) for EVERY site z != 0 with J(z) != 0!
    #     For 2 sites with J = [[h, j], [j, h]] and bare g = [[0, gz], [gz, 0]]:
    #     Eigenvalues of I + J B are d_pm = 1 + (h +- j)(1 - h +- (2/3) gz^3),
    #     and L_pm = (h +- j) / d_pm!
    #     L({0, z}) = -h^2/2 + (2/3) gz^4 - (1/2)(log d_+ + log d_-) + log((exp(L_+) + exp(L_-))/2)!
    two_site_sum_x = [Q(0)] * (N + 1)
    # Also save each site's connected 2-site contribution and check |z|!
    w2_by_site = {}
    for z, jz in J_site.items():
        if z == (0, 0, 0):
            continue
        # Min degree of jz: if min_deg > N//4? Wait: 2-site residual starts at j^4 (order 4*|z|)!
        # Wait: what about j^2 * h^2? h starts at x^6, so j^2 h^2 starts at x^{14} > 10!
        # Let's check ALL z with min_deg(jz) <= N//2 just to be 100% certain!
        min_d = next(k for k in range(N + 1) if jz[k])
        if min_d * 2 > N:
            continue
        gz = g_site.get(z, [Q(0)] * (N + 1))
        gz3 = poly_pow(gz, 3, N)
        gz4 = poly_pow(gz, 4, N)
        L_0z = [Q(0)] * (N + 1)
        for k in range(N + 1):
            L_0z[k] = -h2_x[k] / 2 + Q(2, 3) * gz4[k]
        Z_0z = [Q(0)] * (N + 1)
        for sgn in (1, -1):
            j_s = [h_x[k] + sgn * jz[k] for k in range(N + 1)]
            b_s = [(Q(1) if k == 0 else Q(0)) - h_x[k] + sgn * Q(2, 3) * gz3[k] for k in range(N + 1)]
            d_s = poly_mul(j_s, b_s, N)
            d_s[0] += Q(1)
            l_s = poly_mul(j_s, poly_inv(d_s, N), N)
            ld_s = poly_log(d_s, N)
            ex_s = poly_exp(l_s, N)
            for k in range(N + 1):
                L_0z[k] -= ld_s[k] / 2
                Z_0z[k] += ex_s[k] / 2
        logZ_0z = poly_log(Z_0z, N)
        L_0z = poly_add(L_0z, logZ_0z)
        w2z = poly_sub(L_0z, [2 * c for c in L1_x])
        if any(w2z):
            w2_by_site[z] = w2z
            for k in range(N + 1):
                two_site_sum_x[k] += w2z[k] / 2

    # (e) ALL 1-site-attached 2-site-petal STARS!
    #     A star with center o=0 and m >= 2 distinct leaves {z_1, ..., z_m} contributes
    #     per site: (1/(m+1)) * w_star({0, z_1, ..., z_m})!
    #     Wait: at orders <= x^10, since h_x starts at x^6 and a leaf z contributes
    #     first at degree 4*|z| (for a 4-link petal) or 6*|z| (for a 6-link petal):
    #     - m = 2 leaves {z_1, z_2}: min degree = 4*|z_1| + 4*|z_2| >= 8 (only |z_1|=|z_2|=1 contributes at <= 10!)
    #     - m >= 3 leaves: min degree >= 4*3 = 12 (> 10)!
    #     Wait: what about a 2-leaf star on {0, z_1, z_2} with z_1 != z_2?
    #     Wait: in the 1-site-attached star with NO edges between z_1 and z_2,
    #     the ONLY graphs on {0, z_1, z_2} (with J_{z1 z2} = g_{z1 z2} = 0) through x^10 are:
    #       - 1 octic at 0, 1 quartic at z_1 (4 links), 1 quartic at z_2 (4 links):
    #         weight = (kappa_8 * kappa_4^2 / (4! 4!)) * J(z_1)^4 * J(z_2)^4 = (-17/9) J(z_1)^4 J(z_2)^4!
    #       - Wait: what about 6 links to z_1 and 4 links to z_2? That's order 10!
    #         1 decic (deg 10) at 0, 1 sextic at z_1 (6 links), 1 quartic at z_2 (4 links):
    #         weight = (kappa_10 * kappa_6 * kappa_4 / (6! 4!)) * J(z_1)^6 * J(z_2)^4!
    #       - Wait: compute it EXACTLY using recenter_general on the 3-site star {0, z_1, z_2}
    #         (or our exact (v_o, xi_o) star integral!), for ALL unordered pairs {z_1, z_2}
    #         with 4*|z_1| + 4*|z_2| <= 10 (so |z_1| = |z_2| = 1, 15 unordered pairs of nearest neighbors)!
    #     Wait: ALSO check: per site, a 3-site star {0, z_1, z_2} has 1 center (degree 8) and 2 leaves (degree 4),
    #     so its translational orbit has 1 representative with center at 0!
    #     WAIT A SECOND! CAREFUL ABOUT TRANSLATION COUNTING!!
    #     In sum_{S ni 0} w_S / |S|:
    #       For a fixed unordered pair {z_1, z_2} of distinct neighbors of 0, the set S = {0, z_1, z_2}
    #       has 3 translates containing 0:
    #         - S itself (center at 0, leaves at z_1, z_2)
    #         - S - z_1 (center at -z_1, leaves at 0, z_2 - z_1)
    #         - S - z_2 (center at -z_2, leaves at 0, z_1 - z_2)
    #       ALL THREE translates give the SAME w_star({0, z_1, z_2}), divided by |S| = 3!
    #       So the per-site contribution of ALL 2-leaf stars is simply:
    #         SUM over UNORDERED pairs {z_1, z_2} (z_1 != z_2) of w_star({0, z_1, z_2})!!
    #       (WITHOUT dividing by 3, because fixing the unique center at 0 selects 1 of the 3 translates!)
    #     Let's double check! For a star centered at 0 with 2 distinct leaves {z_1, z_2}:
    #       In the labelled cumulant sum fixing vertex 0 (the octic center) at site 0:
    #       We choose z_1 != 0 and z_2 != 0 (possibly z_1 == z_2 if coincident leaves are allowed — wait:
    #       z_1 == z_2 is ALREADY included in the 2-site term w_tilde_{0, z_1}!!).
    #       For z_1 != z_2 (unordered pair), there are 2 orderings (z_1, z_2) and (z_2, z_1),
    #       which cancel the 1/2! for the two identical quartic leaf vertices!
    #       So per unordered pair {z_1, z_2}, weight is (-272)(-2)^2 / (4! 4!) J(z_1)^4 J(z_2)^4 = (-17/9) J(z_1)^4 J(z_2)^4!
    #       Check against our Part 1 test: w_star0[8] == (-17/9) j1^4 j2^4 per unordered pair! EXACT!

    nn = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
    star_2leaf_x = [Q(0)] * (N + 1)
    # All pairs of nearest neighbors have identical J(z) = J(e_1) and g(z) = g(e_1)!
    # There are comb(6, 2) = 15 unordered pairs of distinct nearest neighbors!
    # Wait: what about |z_1|=1, |z_2|=2? Min order = 4(1) + 4(2) = 12 > 10!
    # So ONLY the 15 pairs of nearest neighbors contribute through x^10!
    j_nn = J_site[(1, 0, 0)]
    g_nn = g_site[(1, 0, 0)]
    # Compute exact w_star({0, e1, e2}) through x^10 using our (v_o, xi_o) star formula (h=h_x, j1=j2=j_nn, g1=g2=g_nn)!
    # Note: since h_x starts at x^6, we compute exact series directly!
    j_nn4 = poly_pow(j_nn, 4, N)
    j_nn6 = poly_pow(j_nn, 6, N)
    # Let's compute L_star({0, e1, e2}) - 2*L({0, e1}) + L({0}) directly via the 2x2 (v_o, xi_o) integral!
    invD1_x = poly_inv(Delta1_x, N)
    one_m_h = [Q(1) - h_x[0]] + [-c for c in h_x[1:]]
    b_nn = [Q(2, 3) * c for c in poly_pow(g_nn, 3, N)]
    a_st = poly_sub(one_m_h, [2 * c for c in poly_mul(poly_mul(h_x, poly_mul(b_nn, b_nn, N), N), invD1_x, N)])
    c_st = poly_sub([Q(-1)] + [Q(0)] * N, [2 * c for c in poly_mul(poly_mul(b_nn, j_nn, N), invD1_x, N)])
    d_st = poly_add([-c for c in h_x], [2 * c for c in poly_mul(poly_mul(one_m_h, poly_mul(j_nn, j_nn, N), N), invD1_x, N)])
    p_l = poly_mul(poly_mul(h_x, b_nn, N), invD1_x, N)
    q_l = poly_mul(j_nn, invD1_x, N)
    det2_st = poly_sub(poly_mul(c_st, c_st, N), poly_mul(a_st, d_st, N))
    inv_det2_st = poly_inv(det2_st, N)
    Z_st = [Q(0)] * (N + 1)
    for s1, s2 in product((1, -1), repeat=2):
        p = [Q(1) - (s1 + s2) * p_l[0]] + [-(s1 + s2) * p_l[k] for k in range(1, N + 1)]
        q = [-(s1 + s2) * q_l[k] for k in range(N + 1)]
        num = poly_sub(
            poly_sub(
                [2 * c for c in poly_mul(c_st, poly_mul(p, q, N), N)],
                poly_mul(d_st, poly_mul(p, p, N), N)
            ),
            poly_mul(a_st, poly_mul(q, q, N), N)
        )
        ex = [c / 2 for c in poly_mul(num, inv_det2_st, N)]
        ep = poly_exp(ex, N)
        for k in range(N + 1):
            Z_st[k] += ep[k] / 4
    L_st_3 = [Q(0)] * (N + 1)
    g_nn4 = poly_pow(g_nn, 4, N)
    logD1_x = poly_log(Delta1_x, N)
    logDet2_st = poly_log(det2_st, N)
    h_over_2D1 = [c / 2 for c in poly_mul(h_x, invD1_x, N)]
    logZ_st = poly_log(Z_st, N)
    for k in range(N + 1):
        L_st_3[k] = (-Q(3, 4) * h2_x[k] + Q(4, 3) * g_nn4[k]
                     + logZ_st[k] - logDet2_st[k] / 2
                     + 2 * (h_over_2D1[k] - logD1_x[k] / 2))
    # Subtract 2 * L({0, e1}) - L({0}) = 2 * w2(e1) + 3 * L1_x
    w_star_pair = [L_st_3[k] - 2 * w2_by_site[(1, 0, 0)][k] - 3 * L1_x[k] for k in range(N + 1)]
    star_2leaf_x = [15 * c for c in w_star_pair]

    # (f) Doubled-link polygons B_poly(x) = -(1/2) int log(1 + F_hat) - (1/6) int F_hat^2
    #     where F(z) = g(z)^2 for z != 0!
    #     Subtract the length-2 term (1/12) sum_z g(z)^4 which is ALREADY in |S| <= 2!
    #     So B_ge3(x) = sum_{l>=3} ((-1)^l / (2l)) (F^{*l})(0)!
    #     Through x^10: l=3 starts at x^8 (triangle 1+1+2), l=4 starts at x^8 (plaquette 1+1+1+1),
    #     l=5 starts at x^{12} (> 10)!
    F_site = {}
    for z, gz in g_site.items():
        if abs(z[0]) + abs(z[1]) + abs(z[2]) <= N // 2:
            Fz = poly_mul(gz, gz, N)
            if any(Fz):
                F_site[z] = Fz
    F2_site = convolve(F_site, F_site, N)
    # F3(0) = sum_z F2(z) * F(z)
    F3_0 = [Q(0)] * (N + 1)
    for z, p in F2_site.items():
        if z in F_site:
            F3_0 = poly_add(F3_0, poly_mul(p, F_site[z], N))
    # F4(0) = sum_z F2(z)^2
    F4_0 = [Q(0)] * (N + 1)
    for z, p in F2_site.items():
        F4_0 = poly_add(F4_0, poly_mul(p, p, N))
    B_ge3_x = [-F3_0[k] / 6 + F4_0[k] / 8 for k in range(N + 1)]
    # Wait: check F3_0 and F4_0 for COINCIDENT sites!
    # In F^{*4}(0), walks 0 -> z1 -> 0 -> z2 -> 0 visit 0 twice (3 distinct sites {0, z1, z2} — a 2-leaf star of doubled edges?
    # NO! Each side has mult 2, so 0 has TWO distinct quartic vertices at site 0:
    #   vertex a at 0 joined by 2 links to z1 and 2 links to z2? No, 0->z1->0->z2->0 has:
    #   vertex 1 at 0 (deg 4: 2 to z1, 2 to z2) -> NO, vertex 1 at 0 has 2 to z1, 2 to z2;
    #   vertex 2 at z1 has 2 to v1, 2 to v3 (at 0); vertex 3 at 0 has 2 to z1, 2 to z2; vertex 4 at z2!
    #   That is a 2-CONNECTED 4-vertex cycle with TWO coincident quartics at site 0 (NOT a star of 2-site blocks)!!
    #   AND what about 0 -> z1 -> 0 -> z1 -> 0 (ONLY 2 SITES {0, z1} with 4 abstract quartic vertices!)?
    #   AHA!! THAT IS ALREADY INCLUDED IN |S| <= 2 (w2_by_site)!!
    #   Let's explicitly check that overlap!
    F4_2site_0 = [Q(0)] * (N + 1)
    for z, Fz in F_site.items():
        F4_2site_0 = poly_add(F4_2site_0, poly_pow(Fz, 4, N))
    # Subtract BOTH the 2-site coincident 4-cycle (6/8 = 3/4 at x^8, already in |S|<=2)
    # AND the 3-site coincident 4-cycle (60/8 = 15/2 at x^8, already in 1-site 2-leaf stars)!
    # At x^8, only F4_0[8] has coincident cycles; for general orders <= 10, separate explicitly at x^8:
    F4_3site_0 = [Q(0)] * (N + 1)
    # Compute 3-site coincident 4-cycle: 0 -> z1 -> 0 -> z2 -> 0 (z1 != z2) plus 0 -> z1 -> z1+z2 -> z1 -> 0 (z2 != -z1)
    # Wait: each pair of distinct z1, z2 gives 2 walks (0->z1->0->z2->0 and 0->z1->z1+z2->z1->0 -> total 4 walks per unordered pair!)
    # Check: 15 unordered nn pairs * 4 = 60 walks!
    nn_set = list(F_site.keys())
    for idx_a, za in enumerate(nn_set):
        Fa = F_site[za]
        da = next(k for k in range(N + 1) if Fa[k])
        if 2 * da > N:
            continue
        Fa2 = poly_mul(Fa, Fa, N)
        for zb in nn_set[idx_a + 1:]:
            Fb = F_site[zb]
            db = next(k for k in range(N + 1) if Fb[k])
            if 2 * da + 2 * db > N:
                continue
            Fb2 = poly_mul(Fb, Fb, N)
            p_ab = poly_mul(Fa2, Fb2, N)
            for k in range(N + 1):
                F4_3site_0[k] += 4 * p_ab[k]
    B_ge3_no_2site_or_star_x = [B_ge3_x[k] - F4_2site_0[k] / 8 - F4_3site_0[k] / 8 for k in range(N + 1)]

    # Convert all approximations to t = tanh(K) and subtract 3 log cosh K!
    def to_t_excess(P_x):
        return poly_sub(poly_compose(P_x, x_of_t, N), three_log_cosh_t)

    approx_list = [
        ("Gaussian alone", P_gauss_x),
        ("Gaussian + C (Thm 8)", poly_add(P_gauss_x, C_x)),
        ("Gaussian + C + |S|<=2 residual", poly_add(poly_add(P_gauss_x, C_x), poly_add(L1_x, two_site_sum_x))),
        ("Gaussian + C + |S|<=2 + 1-site 2-leaf stars",
         poly_add(poly_add(P_gauss_x, C_x), poly_add(poly_add(L1_x, two_site_sum_x), star_2leaf_x))),
        ("Gaussian + C + |S|<=2 + 1-site stars + B_{>=3} (disjoint)",
         poly_add(poly_add(poly_add(P_gauss_x, C_x), poly_add(poly_add(L1_x, two_site_sum_x), star_2leaf_x)),
                  B_ge3_no_2site_or_star_x)),
    ]

    print(f"\n  {'Approximation':<58s} | {'t^4':>6s} | {'t^6':>6s} | {'t^8':>10s} | {'err(t^8)':>10s} | {'t^10':>10s}")
    print("  " + "-" * 112)
    for name, Px in approx_list:
        Pt = to_t_excess(Px)
        err8 = Pt[8] - exact_cubic_t[8]
        print(f"  {name:<58s} | {str(Pt[4]):>6s} | {str(Pt[6]):>6s} | {str(Pt[8]):>10s} | {str(err8):>10s} | {str(Pt[10]):>10s}")
    print("  " + "-" * 112)
    print(f"  {'EXACT 3D simple cubic Ising pressure':<58s} | {'3':>6s} | {'22':>6s} | {'375/2':>10s} | {'0':>10s} | {'1980':>10s}")

    # -----------------------------------------------------------------------
    # PART 3: EXACT DIAGRAM-BY-DIAGRAM ANATOMY OF THE t^8 ERROR!
    # -----------------------------------------------------------------------
    print("\n" + "=" * 72)
    print("PART 3: Complete diagram-by-diagram anatomy of the omitted t^8 error")
    print("=" * 72)
    # Check what is missing from Gaussian + C + |S|<=2 at order x^8 (= t^8, since all lower orders match!):
    P_2site_t = to_t_excess(poly_add(poly_add(P_gauss_x, C_x), poly_add(L1_x, two_site_sum_x)))
    missing_from_2site = exact_cubic_t[8] - P_2site_t[8]
    print(f"  Total missing at t^8 from (Gaussian + C + |S|<=2): {missing_from_2site}")

    # Let's compute EVERY single residual diagram topology on |S| >= 3 at order x^8!
    # 1. 3-site site-star (1-site-reducible in sites): splits into:
    #    (1a) 3-site octic-quartic-quartic star (1-vertex-reducible): 15 * (-17/9) = -85/3
    #    (1b) 3-site coincident doubled 4-cycle (1-site-reducible, 2-vertex-conn): 15 * (+1/2) = +15/2
    d_star_site = star_2leaf_x[8]
    d_star_octic = Q(-85, 3)
    d_doubled_4cyc_3site = Q(60, 8)   # = +15/2
    assert d_star_site == d_star_octic + d_doubled_4cyc_3site

    # 2. 3-site doubled triangle (3 quartics at 0, z1, z2 with mult 2, 2, 2):
    d_doubled_tri = -F3_0[8] / 6

    # 3. 4-site doubled 4-cycle on unit plaquettes (2-site-connected):
    assert F4_0[8] == W[4][(0, 0, 0)]
    d_doubled_4cyc_4site = Q(W[4][(0, 0, 0)] - 6 - 60, 8)  # 24/8 = +3

    # 4. 3-site sextic-quartic-quartic triangle (1 sextic at 0, 2 quartics at distinct nn z1, z2;
    #    3 bare links 0-z1, 3 bare links 0-z2, 1 bare link z1-z2 of length 2!!):
    #    Wait: g(z1) = x, g(z2) = x, and what is g(z1 - z2) at order x^2?!
    #    - If z1 = -z2 (opposite neighbors, |z1-z2| = 2 along one axis): 3 unordered pairs,
    #      number of 2-step walks from z1 to z2 = 1 -> g(z1-z2) = 1 * x^2!
    #    - If z1 perpendicular to z2 (|z1-z2| = 2 on a face diagonal): 12 unordered pairs,
    #      number of 2-step walks from z1 to z2 = 2 -> g(z1-z2) = 2 * x^2!
    #    Sum of g(z1-z2)[2] over all 15 unordered pairs {z1, z2}: 3*1 + 12*2 = 27!
    #    Graph weight per unordered pair {z1, z2} (with sextic fixed at 0):
    #      kappa_6 * kappa_4^2 / (3! 3! 1!) * 1 (2 assignments of the 2 quartics to {z1,z2} cancel 1/2!)
    #      = 16 * 4 / 36 = 64 / 36 = 16/9!
    #    Total contribution: (16/9) * 27 = +48!!
    sum_g_diff2 = sum(
        g_site[(z1[0] - z2[0], z1[1] - z2[1], z1[2] - z2[2])][2]
        for idx, z1 in enumerate(nn) for z2 in nn[idx + 1:]
    )
    assert sum_g_diff2 == 27
    d_sextic_tri = Q(16 * 4, 36) * sum_g_diff2  # = +48

    # 5. WAIT: Check 3-site alternating (3, 1, 3, 1) ring with COINCIDENT sites — ALREADY in A_ring!
    #    Check 4-site alternating (3, 1, 3, 1) ring on plaquettes — ALREADY in A_ring!
    #    Check 4-site (2, 1, 1) K4-like graph? On bipartite Z^3, any K4 needs non-bipartite edges -> order >= 10!
    #    Check 3-site 1-sextic + 1-quartic? That's only 2 sites (already in |S|=2)!
    #    Check 4-site 2-sextics? Min edges = 6 -> no, 4 sites need >= 8 edges? Wait: sum deg >= 4+4+4+4 = 16 -> >= 8 edges!
    #    Only 4 quartics can have 8 edges on 4 sites!

    # Wait: sum our 4 residual topologies at x^8 and compare with missing_from_2site!
    # Check ALSO: what about A_ring_x[8] split by site support? (Already included in C_x!)
    accounted = d_star_octic + d_doubled_tri + d_doubled_4cyc_3site + d_doubled_4cyc_4site + d_sextic_tri
    print(f"  1. 3-site octic-quartic-quartic star (1-site-reducible) : {d_star_octic}")
    print(f"  2. 3-site doubled triangle (2-connected)                : {d_doubled_tri}")
    print(f"  3. 3-site coincident doubled 4-cycle (2-connected)      : {d_doubled_4cyc_3site}")
    print(f"  4. 4-site plaquette doubled 4-cycle (2-connected)       : {d_doubled_4cyc_4site}")
    print(f"  5. 3-site sextic-quartic-quartic (3,3,1) tri (2-conn.)  : {d_sextic_tri}")
    print(f"  ------------------------------------------------------------------")
    print(f"  Sum of these 5 residual topologies                      : {accounted}")
    print(f"  Exact missing t^8 from (Gaussian + C + |S|<=2)          : {missing_from_2site}")
    print(f"  Difference (unaccounted at t^8)                         : {missing_from_2site - accounted}")
    assert missing_from_2site - accounted == 0, f"Still missing {missing_from_2site - accounted}!"

    # Also cross-check against resummation.tex Section 7 table (Sites=3: -103/6, Sites=4: +17/3)!
    # Remember: Section 7 table is for w_S (BEFORE subtracting C_x = A_ring_x)!
    # At x^8, A_ring_x[8] = (1/4) (Q*Q)(0)[8] = (1/4)*(4/9) sum_{z1,z2,z3} g(z1)^3 g(z2-z1) g(z3-z2)^3 g(-z3):
    #   Only unit steps (|step|=1) contribute at x^8 -> same 90 closed 4-step walks!
    #   - 2 sites (6 walks): (1/9)*6 = 2/3 (Wait: in w_S, 2-site includes this!)
    #   - 3 sites (60 walks): (1/9)*60 = 20/3
    #   - 4 sites (24 walks): (1/9)*24 = 8/3!
    #   Check!
    #   - Total 3-site w_3[8] = d_star_octic + d_doubled_tri + d_doubled_4cyc_3site + d_sextic_tri + 20/3:
    w3_check = d_star_octic + d_doubled_tri + d_doubled_4cyc_3site + d_sextic_tri + Q(20, 3)
    #   - Total 4-site w_4[8] = d_doubled_4cyc_4site + 8/3:
    w4_check = d_doubled_4cyc_4site + Q(8, 3)
    print(f"\n  Cross-check against resummation.tex Section 7 table (w_S before C):")
    print(f"    3-site total at t^8: {w3_check}  (table: -103/6)")
    print(f"    4-site total at t^8: {w4_check}  (table: +17/3)")
    assert w3_check == Q(-103, 6)
    assert w4_check == Q(17, 3)
    print("  EXACT MATCH with Section 7 table (-103/6 and +17/3)!")

    # Final summary of first omitted coefficient for the 1-site-attached reduction!
    omitted_after_site_star = d_doubled_tri + d_doubled_4cyc_4site + d_sextic_tri
    omitted_after_vertex_star = omitted_after_site_star + d_doubled_4cyc_3site
    print(f"\n  CONCLUSION ON FIRST OMITTED COEFFICIENT:")
    print(f"    - Gaussian + C (Thm 8) alone: first omitted at t^4 is +1/2 (2-site 4-bare-link)")
    print(f"    - Gaussian + C + |S|<=2:      first omitted at t^8 is {missing_from_2site}")
    print(f"    - Gaussian + C + |S|<=2 + 1-site-attached stars (site-level, incl. coinc. 4-cyc):")
    print(f"        captures octic star (-85/3) + 3-site coinc. dbl 4-cyc (+15/2) = {d_star_site},")
    print(f"        first omitted at t^8 is {omitted_after_site_star}")
    print(f"        (= {d_doubled_tri} [doubled tri] + {d_doubled_4cyc_4site} [4-site dbl 4-cyc] + {d_sextic_tri} [sextic (3,3,1) tri])")
    print(f"    - Gaussian + C + |S|<=2 + 1-vertex-attached blocks (abstract-vertex cut only):")
    print(f"        captures octic star (-85/3), omits {omitted_after_vertex_star} at t^8")
    print(f"    - Even adding doubled polygons B_{{>=3}} STILL omits +{d_sextic_tri} t^8")
    print(f"      from the 2-connected 3-site sextic-quartic-quartic (3,3,1) triangle!")


if __name__ == '__main__':
    test_star_factorization()
    test_cubic_pressure_reductions()
    print("\nALL TASK 3 EXACT RATIONAL CHECKS PASSED!")
