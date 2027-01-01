"""Independent 2D square-lattice falsification test for Task 3.

Verifies that on the 2D square lattice (d = 2, coordination number 4),
the exact 1-site-attached star reduction (Gaussian + C + |S|<=2 + 1-site 2-leaf stars)
matches Onsager's exact high-temperature pressure at t^4 (1) and t^6 (2),
and FAILS ALREADY AT t^8 by EXACTLY -7/9 (whereas on d=3 the three 2-connected
topologies cancel accidentally via -(7/18) d (d - 3) = 0, hiding the error until t^10!).

Standard library only (fractions.Fraction).
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

from test_residual_blocks import (
    poly_add, poly_sub, poly_mul, poly_pow, poly_inv, poly_exp, poly_log,
    poly_compose, poly_revert,
)


def square_walks(max_len):
    W = [{(0, 0): 1}]
    dirs = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    for _ in range(max_len):
        prev = W[-1]
        nxt = defaultdict(int)
        for (x, y), cnt in prev.items():
            for dx, dy in dirs:
                nxt[(x + dx, y + dy)] += cnt
        W.append(dict(nxt))
    return W


def convolve_2d(A_dict, B_dict, max_deg):
    out = defaultdict(lambda: [Q(0)] * (max_deg + 1))
    for za, pa in A_dict.items():
        da = next((k for k in range(max_deg + 1) if pa[k]), None)
        if da is None:
            continue
        for zb, pb in B_dict.items():
            db = next((k for k in range(max_deg + 1) if pb[k]), None)
            if db is None or da + db > max_deg:
                continue
            zc = (za[0] + zb[0], za[1] + zb[1])
            prod_ab = poly_mul(pa, pb, max_deg)
            dest = out[zc]
            for k in range(da + db, max_deg + 1):
                dest[k] += prod_ab[k]
    return {z: p for z, p in out.items() if any(p)}


def main():
    N = 10
    W = square_walks(N)
    b_x = [Q(W[n].get((0, 0), 0)) for n in range(N + 1)]
    inv_b = poly_inv(b_x, N)

    all_sites = set()
    for n in range(N + 1):
        all_sites.update(W[n].keys())
    all_sites.discard((0, 0))

    g_site = {}
    for z in all_sites:
        Rz = [Q(W[n].get(z, 0)) for n in range(N + 1)]
        gz = poly_mul(Rz, inv_b, N)
        if any(gz):
            g_site[z] = gz

    # Exact Onsager 2D square-lattice excess pressure P(K,0) - log 2 - 2 log cosh K:
    # Known exact high-T series: t^4 + 2 t^6 + (9/2) t^8 + 12 t^10 + ...
    # Verify independently from Onsager's exact integral:
    #   P - log 2 - 2 log cosh K = (1/2) int log[1 - 2 t (1 - t^2) (cos x + cos y) / (1 + t^2)^2] + log(1 + t^2)
    #   With w = t(1 - t^2) / (1 + t^2)^2:
    #     (1/2) int log(1 - 2 w (cos x + cos y)) = -(1/2) sum_{n>=1} (W[2n][0] / (2n)) w^{2n}
    #   Wait: check that! (2(cos x + cos y))^{2n} averaged over T^2 IS W[2n][0] (2D closed walks)!
    #   Let's compute Onsager's EXACT series from scratch right here!
    one_plus_t2 = [Q(1), Q(0), Q(1)] + [Q(0)] * (N - 2)
    t_num = [Q(0), Q(1), Q(0), Q(-1)] + [Q(0)] * (N - 3)
    w_t = poly_mul(t_num, poly_inv(poly_pow(one_plus_t2, 2, N), N), N)
    onsager_t = poly_log(one_plus_t2, N)
    for m in range(2, N + 1, 2):
        wm = poly_pow(w_t, m, N)
        coeff = Q(-W[m].get((0, 0), 0), 2 * m)
        for k in range(N + 1):
            onsager_t[k] += coeff * wm[k]
    print(f"Exact 2D Onsager excess pressure (t^2..t^10 even): {[onsager_t[k] for k in range(2, 11, 2)]}")
    assert [onsager_t[k] for k in (2, 4, 6, 8, 10)] == [Q(0), Q(1), Q(2), Q(9, 2), Q(12)]

    # Mapping x <-> t
    twoK = [Q(0), Q(2)] + [Q(0)] * (N - 1)
    e2K = poly_exp(twoK, N)
    tanh_K = poly_mul(
        [e2K[k] - (Q(1) if k == 0 else Q(0)) for k in range(N + 1)],
        poly_inv([e2K[k] + (Q(1) if k == 0 else Q(0)) for k in range(N + 1)], N),
        N
    )
    K_x = [Q(0)] + b_x[:N]
    t_of_x = poly_compose(tanh_K, K_x, N)
    x_of_t = poly_revert(t_of_x, N)
    two_log_cosh_t = [-c for c in poly_log([Q(1), Q(0), Q(-1)] + [Q(0)] * (N - 2), N)]

    # Gaussian background
    log_b = poly_log(b_x, N)
    minus_int_log = [Q(0)] + [Q(W[n].get((0, 0), 0), n) for n in range(1, N + 1)]
    P_gauss_x = [Q(0)] + [(b_x[k] - log_b[k] + minus_int_log[k]) / 2 for k in range(1, N + 1)]

    # T, Q, A_ring, H, h, C, J
    T_site = {z: poly_pow(gz, 3, N) for z, gz in g_site.items() if abs(z[0]) + abs(z[1]) <= N // 3}
    Q_site = {z: [Q(2, 3) * c for c in p] for z, p in convolve_2d(g_site, T_site, N).items()}
    Q2_site = convolve_2d(Q_site, Q_site, N)
    A_ring_x = [c / 4 for c in Q2_site.get((0, 0), [Q(0)] * (N + 1))]
    gQ_site = convolve_2d(g_site, Q_site, N)
    gQ2_site = convolve_2d(g_site, Q2_site, N)
    H_site = defaultdict(lambda: [Q(0)] * (N + 1))
    for d in (g_site, gQ_site, gQ2_site):
        for z, p in d.items():
            H_site[z] = poly_add(H_site[z], p)
    H_site = {z: p for z, p in H_site.items() if any(p)}
    H0 = H_site.get((0, 0), [Q(0)] * (N + 1))
    HH0 = [Q(0)] * (N + 1)
    for z, p in H_site.items():
        HH0 = poly_add(HH0, poly_mul(p, p, N))
    h_x = [Q(0)] * (N + 1)
    for k in range(1, N + 1):
        h_x[k] = H0[k] - sum(h_x[a] * HH0[k - a] for a in range(1, k))
    h2_x = poly_mul(h_x, h_x, N)
    C_x = [A_ring_x[k] + h2_x[k] / 4 - poly_mul(h_x, H0, N)[k] / 2 for k in range(N + 1)]
    HH_site = convolve_2d(H_site, H_site, 4)
    J_site = {}
    for z in set(H_site.keys()) | set(HH_site.keys()):
        p = H_site.get(z, [Q(0)] * (N + 1))[:]
        if z in HH_site:
            p = poly_sub(p, poly_mul(h_x, HH_site[z] + [Q(0)] * (N - 4), N))
        if any(p):
            J_site[z] = p

    # 1-site & 2-site residuals
    Delta1_x = [Q(1) if k == 0 else (h_x[k] - h2_x[k]) for k in range(N + 1)]
    L1_x = poly_add(
        [-c / 4 for c in h2_x],
        poly_sub([c / 2 for c in poly_mul(h_x, poly_inv(Delta1_x, N), N)],
                 [c / 2 for c in poly_log(Delta1_x, N)])
    )
    two_site_sum_x = [Q(0)] * (N + 1)
    w2_by_site = {}
    for z, jz in J_site.items():
        if z == (0, 0):
            continue
        min_d = next(k for k in range(N + 1) if jz[k])
        if min_d * 2 > N:
            continue
        gz = g_site.get(z, [Q(0)] * (N + 1))
        gz3 = poly_pow(gz, 3, N)
        gz4 = poly_pow(gz, 4, N)
        L_0z = [-h2_x[k] / 2 + Q(2, 3) * gz4[k] for k in range(N + 1)]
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
        L_0z = poly_add(L_0z, poly_log(Z_0z, N))
        w2z = poly_sub(L_0z, [2 * c for c in L1_x])
        if any(w2z):
            w2_by_site[z] = w2z
            for k in range(N + 1):
                two_site_sum_x[k] += w2z[k] / 2

    # 1-site 2-leaf stars on Z^2: comb(4, 2) = 6 unordered pairs of nearest neighbors!
    j_nn = J_site[(1, 0)]
    g_nn = g_site[(1, 0)]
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
            poly_sub([2 * c for c in poly_mul(c_st, poly_mul(p, q, N), N)],
                     poly_mul(d_st, poly_mul(p, p, N), N)),
            poly_mul(a_st, poly_mul(q, q, N), N)
        )
        ep = poly_exp([c / 2 for c in poly_mul(num, inv_det2_st, N)], N)
        for k in range(N + 1):
            Z_st[k] += ep[k] / 4
    g_nn4 = poly_pow(g_nn, 4, N)
    L_st_3 = [
        -Q(3, 4) * h2_x[k] + Q(4, 3) * g_nn4[k] + poly_log(Z_st, N)[k] - poly_log(det2_st, N)[k] / 2
        + 2 * (poly_mul(h_x, invD1_x, N)[k] / 2 - poly_log(Delta1_x, N)[k] / 2)
        for k in range(N + 1)
    ]
    w_star_pair = [L_st_3[k] - 2 * w2_by_site[(1, 0)][k] - 3 * L1_x[k] for k in range(N + 1)]
    star_2leaf_x = [6 * c for c in w_star_pair]

    P_star_x = poly_add(poly_add(P_gauss_x, C_x), poly_add(poly_add(L1_x, two_site_sum_x), star_2leaf_x))
    P_star_t = poly_sub(poly_compose(P_star_x, x_of_t, N), two_log_cosh_t)

    print(f"2D Gaussian + C + |S|<=2 + 1-site stars (t^2..t^10 even): {[P_star_t[k] for k in range(2, 11, 2)]}")
    diff8 = onsager_t[8] - P_star_t[8]
    diff10 = onsager_t[10] - P_star_t[10]
    print(f"2D Exact minus 1-site star at t^8  = {diff8}  (formula -(7/18)*d*(d-3) at d=2 = +7/9)")
    print(f"2D Exact minus 1-site star at t^10 = {diff10}")
    assert P_star_t[4] == Q(1) and P_star_t[6] == Q(2)
    assert diff8 == Q(7, 9)
    print("PASS: Confirmed! The t^8 exactness of 1-site stars on Z^3 is purely an accidental")
    print("      d=3 root of -(7/18) d(d-3) = 0; on Z^2 it fails at t^8 by exactly +7/9!")


if __name__ == '__main__':
    main()
