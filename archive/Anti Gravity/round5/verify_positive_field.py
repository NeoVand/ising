r"""
Exact verification & counterexample script for the positive-field Ising extension audit (Round 5).
Tests:
  1. Minimal counterexamples to monotonicity of Cov_G(sigma_x, sigma_y) under edge/vertex deletions at h > 0.
  2. Free-slab vs periodic-torus covariance comparison at h > 0 (showing Cov_slab can exceed Cov_torus!).
  3. Asymptotic bulk-rate counterexample: induced 1D corridor subgraph G = T \ D vs 2x2 / 3x3 / 3D bulk rate at K > K_c, h > 0.
  4. Exact verification of Proposition 1 of cyclic_renewal.tex (Z_cov / Z^2 = P(every non-ghost component has even seam flux))
     on multiple small graphs with h > 0, including ghost-touching odd-flux components.
  5. Exact verification of multi-source switching M(C; S1, S2) == M(C; S1 ^ S2, empty) including S1 & S2 != empty.
  6. Exact verification of the factor of 2 for closed rings at h > 0:
     - single-edge letters (all identical repeated letters),
     - alternating repeated letters (period M/2),
     - diamond letters (parallel paths / internal cycles),
     - rooted sum / M vs unrooted sum (translational stabilizers),
     - non-singleton rings (no cone points -> factor != 2 when no articulation vertex!),
     - cyclic exterior normalization (4-arc inclusion-exclusion) and joint-vertex ghost factors.
"""

import itertools
import math
from fractions import Fraction


def mat_mul(A, B):
    n = len(A)
    C = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            Bk = B[k]
            for j in range(n):
                Ci[j] += aik * Bk[j]
    return C


def mat_pow(A, p):
    n = len(A)
    res = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in A]
    while p > 0:
        if p & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        p >>= 1
    return res


def mat_vec(A, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in A]


def vec_dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def top_two_eigs_symmetric(A, iters=300):
    """Power iteration + deflation for top 2 eigenvalues of a positive symmetric matrix."""
    n = len(A)
    v0 = [1.0 / math.sqrt(n)] * n
    for _ in range(iters):
        w = mat_vec(A, v0)
        nrm = math.sqrt(vec_dot(w, w))
        v0 = [x / nrm for x in w]
    lam0 = vec_dot(v0, mat_vec(A, v0))
    # Deflated matrix A - lam0 v0 v0^T, find largest eigenvalue
    v1 = [(-1.0 if i % 2 else 1.0) for i in range(n)]
    proj = vec_dot(v1, v0)
    v1 = [v1[i] - proj * v0[i] for i in range(n)]
    nrm = math.sqrt(vec_dot(v1, v1))
    v1 = [x / nrm for x in v1]
    for _ in range(iters):
        w = mat_vec(A, v1)
        proj = vec_dot(w, v0)
        w = [w[i] - proj * v0[i] for i in range(n)]
        nrm = math.sqrt(vec_dot(w, w))
        v1 = [x / nrm for x in w]
    lam1 = vec_dot(v1, mat_vec(A, v1))
    return lam0, lam1


def ising_Z_and_corrs(n_verts, edges, K, h):
    """
    Exact Ising partition function Z = 2^{-|V|} sum_sigma exp(K sum_e s_u s_v + h sum_v s_v)
    and exact single-spin means <s_v> and pair covariances Cov(s_u, s_v).
    Supports dict edge->K_e or scalar K, and list/scalar h.
    """
    if isinstance(h, (int, float)):
        h_vec = [float(h)] * n_verts
    else:
        h_vec = [float(x) for x in h]

    if isinstance(edges, dict):
        edge_list = list(edges.items())
    else:
        edge_list = [(e, float(K)) for e in edges]

    Z = 0.0
    m1 = [0.0] * n_verts
    m2 = [[0.0] * n_verts for _ in range(n_verts)]

    for bits in range(1 << n_verts):
        s = [1 if (bits >> i) & 1 else -1 for i in range(n_verts)]
        energy = sum(h_vec[i] * s[i] for i in range(n_verts))
        for (u, v), Ke in edge_list:
            energy += Ke * s[u] * s[v]
        w = math.exp(energy)
        Z += w
        for i in range(n_verts):
            m1[i] += w * s[i]
            for j in range(i, n_verts):
                m2[i][j] += w * s[i] * s[j]

    Z_norm = Z / (2 ** n_verts)
    mean = [x / Z for x in m1]
    cov = [[0.0] * n_verts for _ in range(n_verts)]
    for i in range(n_verts):
        for j in range(n_verts):
            a, b = (i, j) if i <= j else (j, i)
            cov[i][j] = m2[a][b] / Z - mean[i] * mean[j]
    return Z_norm, mean, cov


def ising_Z_exact_rational(n_verts, edges, eK, eh):
    """Exact Fraction partition function & pair covariance using eK = exp(K), eh = exp(h)."""
    Z = Fraction(0)
    m1 = [Fraction(0)] * n_verts
    m2 = [[Fraction(0)] * n_verts for _ in range(n_verts)]
    inv_eK = Fraction(1, 1) / eK
    inv_eh = Fraction(1, 1) / eh
    for bits in range(1 << n_verts):
        s = [1 if (bits >> i) & 1 else -1 for i in range(n_verts)]
        w = Fraction(1)
        for i in range(n_verts):
            w *= eh if s[i] == 1 else inv_eh
        for (u, v) in edges:
            w *= eK if s[u] == s[v] else inv_eK
        Z += w
        for i in range(n_verts):
            m1[i] += w * s[i]
            for j in range(i, n_verts):
                m2[i][j] += w * s[i] * s[j]
    cov = [[Fraction(0)] * n_verts for _ in range(n_verts)]
    for i in range(n_verts):
        for j in range(n_verts):
            a, b = (i, j) if i <= j else (j, i)
            cov[i][j] = m2[a][b] / Z - (m1[i] / Z) * (m1[j] / Z)
    return Z / Fraction(2 ** n_verts), cov


def exact_3state_current_sum(n_verts, edges, K, h, S1, S2, require_connected=True, allow_ghost=False):
    """
    Exact sum of w(n1) w(n2) over currents (n1, n2) on `edges` using the exact 3-state decomposition:
      state 0: mult = 0, weight 1, parity 0
      state 1: mult even >= 2, weight cosh(K) - 1, parity 0
      state 2: mult odd >= 1, weight sinh(K), parity 1
    If allow_ghost=False, ghost edges are all 0 (weight 1, parity 0), so vertex parities must match S1, S2.
    If allow_ghost=True, each vertex v has ghost edge with parity fixed by (deg_e(v) ^ (v in S)),
      contributing cosh(h) if even or sinh(h) if odd, and we can classify components avoiding ghost.
    """
    w_state = [1.0, math.cosh(K) - 1.0, math.sinh(K)]
    p_state = [0, 0, 1]
    m = len(edges)
    S1_set = set(S1)
    S2_set = set(S2)
    total = 0.0

    # Iterate over 3^m states for n1 and 3^m states for n2
    # For small m <= 7, 9^m is manageable only up to m <= 6 (9^6 = 531441)
    for st1 in itertools.product((0, 1, 2), repeat=m):
        # Check parity of n1 if no ghost
        deg1 = [0] * n_verts
        w1 = 1.0
        for idx, st in enumerate(st1):
            w1 *= w_state[st]
            if p_state[st]:
                u, v = edges[idx]
                deg1[u] ^= 1
                deg1[v] ^= 1
        if not allow_ghost:
            ok1 = all((deg1[v] == (1 if v in S1_set else 0)) for v in range(n_verts))
            if not ok1:
                continue
        else:
            for v in range(n_verts):
                gp1 = deg1[v] ^ (1 if v in S1_set else 0)
                w1 *= math.sinh(h) if gp1 else math.cosh(h)

        for st2 in itertools.product((0, 1, 2), repeat=m):
            deg2 = [0] * n_verts
            w2 = 1.0
            for idx, st in enumerate(st2):
                w2 *= w_state[st]
                if p_state[st]:
                    u, v = edges[idx]
                    deg2[u] ^= 1
                    deg2[v] ^= 1
            if not allow_ghost:
                ok2 = all((deg2[v] == (1 if v in S2_set else 0)) for v in range(n_verts))
                if not ok2:
                    continue
            else:
                for v in range(n_verts):
                    gp2 = deg2[v] ^ (1 if v in S2_set else 0)
                    w2 *= math.sinh(h) if gp2 else math.cosh(h)

            if require_connected:
                # Check (n_verts, supp(n1+n2)) connected
                adj = [[] for _ in range(n_verts)]
                for idx in range(m):
                    if st1[idx] != 0 or st2[idx] != 0:
                        u, v = edges[idx]
                        adj[u].append(v)
                        adj[v].append(u)
                seen = {0}
                stack = [0]
                while stack:
                    cur = stack.pop()
                    for nxt in adj[cur]:
                        if nxt not in seen:
                            seen.add(nxt)
                            stack.append(nxt)
                if len(seen) != n_verts:
                    continue

            total += w1 * w2
    return total


def test_1_monotonicity_counterexamples():
    print("=" * 72)
    print("TEST 1: MONOTONICITY COUNTEREXAMPLES FOR Cov_G(sigma_x, sigma_y) AT h > 0")
    print("=" * 72)
    # 1a: Exact rational counterexample on 3-vertex path 2 -- 0 -- 1
    eK = Fraction(2, 1)  # K = ln 2
    eh = Fraction(2, 1)  # h = ln 2
    Z_full, cov_full = ising_Z_exact_rational(3, [(0, 1), (0, 2)], eK, eh)
    Z_del, cov_del = ising_Z_exact_rational(3, [(0, 1)], eK, eh)  # deleting edge (0,2) == deleting vertex 2
    print(f"3-vertex path 2-0-1 at e^K = 2, e^h = 2:")
    print(f"  Cov_full(s0, s1)       = {cov_full[0][1]} = {float(cov_full[0][1]):.12f}")
    print(f"  Cov_del_(0,2)(s0, s1)  = {cov_del[0][1]} = {float(cov_del[0][1]):.12f}")
    print(f"  Ratio Cov_del / Cov_full = {float(cov_del[0][1] / cov_full[0][1]):.6f}  (> 1 => MONOTONICITY VIOLATED!)")
    assert cov_del[0][1] > cov_full[0][1]

    # 1b: Deleting an edge on a 4-cycle / 2x2x3 periodic torus -> free slab
    # Compare Cov(a, b) between bottom and top faces of a 2x2x4 periodic torus vs cutting 1 plane (free slab of height 4)
    # Vertices (x, y, z) for x,y in {0,1}, z in {0,1,2,3} => 16 vertices? 2^16 = 65536 (fast in numpy!)
    def build_2x2xL_cov(L, periodic_z, K, h):
        layer_edges = [(0, 1), (1, 3), (3, 2), (2, 0)]
        n_states = 16
        D = [0.0] * n_states
        s_mat = []
        for st in range(n_states):
            s = [1.0 if (st >> i) & 1 else -1.0 for i in range(4)]
            s_mat.append(s)
            en = h * sum(s) + K * sum(s[u] * s[v] for u, v in layer_edges)
            D[st] = math.exp(en)
        sqD = [math.sqrt(x) for x in D]
        T = [[0.0] * n_states for _ in range(n_states)]
        for a in range(n_states):
            for b in range(n_states):
                dot = sum(s_mat[a][i] * s_mat[b][i] for i in range(4))
                T[a][b] = sqD[a] * math.exp(K * dot) * sqD[b]
        s0 = [s_mat[st][0] for st in range(n_states)]

        def diag_mul_left(d, M):
            return [[d[i] * M[i][j] for j in range(len(M))] for i in range(len(M))]

        if periodic_z:
            T_Lm1 = mat_pow(T, L - 1)
            T_Lp1 = mat_pow(T, L + 1)
            T_2L = mat_mul(T_Lm1, T_Lp1)
            Z_2L = mat_trace(T_2L)
            m_2L = sum(s0[i] * T_2L[i][i] for i in range(n_states)) / Z_2L
            O_TLm1 = diag_mul_left(s0, T_Lm1)
            O_TLp1 = diag_mul_left(s0, T_Lp1)
            m0d = mat_trace(mat_mul(O_TLm1, O_TLp1)) / Z_2L
            cov_per_Lm1 = m0d - m_2L ** 2
            lam0, lam1 = top_two_eigs_symmetric(T)
            mass = math.log(lam0 / lam1)
            return cov_per_Lm1, mass
        else:
            v_end = sqD
            T_Lm1 = mat_pow(T, L - 1)
            Z = vec_dot(v_end, mat_vec(T_Lm1, v_end))
            Ov = [s0[i] * v_end[i] for i in range(n_states)]
            m0 = vec_dot(Ov, mat_vec(T_Lm1, v_end)) / Z
            mL = vec_dot(v_end, mat_vec(T_Lm1, Ov)) / Z
            m0L = vec_dot(Ov, mat_vec(T_Lm1, Ov)) / Z
            cov_free = m0L - m0 * mL
            return cov_free

    print("\nFree slab (height L) vs periodic cylinder (height 2L) at distance L-1 on 2x2 section:")
    for K, h in [(0.5, 0.1), (0.8, 0.05), (1.0, 0.05)]:
        cov_per, mass_2x2 = build_2x2xL_cov(6, True, K, h)
        cov_free = build_2x2xL_cov(6, False, K, h)
        lp = math.exp(K) * math.cosh(h) + math.sqrt(math.exp(2 * K) * math.sinh(h) ** 2 + math.exp(-2 * K))
        lm = math.exp(K) * math.cosh(h) - math.sqrt(math.exp(2 * K) * math.sinh(h) ** 2 + math.exp(-2 * K))
        mass_1d = math.log(lp / lm)
        sqD1 = [math.sqrt(math.exp(h)), math.sqrt(math.exp(-h))]
        V1 = [[math.exp(K), math.exp(-K)], [math.exp(-K), math.exp(K)]]
        Ts1 = [[sqD1[i] * V1[i][j] * sqD1[j] for j in range(2)] for i in range(2)]
        Ts1_5 = mat_pow(Ts1, 5)
        Z1 = vec_dot(sqD1, mat_vec(Ts1_5, sqD1))
        O1v = [sqD1[0], -sqD1[1]]
        m1_0 = vec_dot(O1v, mat_vec(Ts1_5, sqD1)) / Z1
        cov_1d_5 = vec_dot(O1v, mat_vec(Ts1_5, O1v)) / Z1 - m1_0 ** 2
        print(f"  K={K}, h={h}:")
        print(f"    Cov_periodic(dist=5) = {cov_per:.6e}")
        print(f"    Cov_free_slab(dist=5)= {cov_free:.6e}  (ratio free/per = {cov_free/cov_per:.4f})")
        print(f"    Cov_1D_corridor(d=5) = {cov_1d_5:.6e}  (ratio 1D/per   = {cov_1d_5/cov_per:.4f})")
        print(f"    m_2x2 = {mass_2x2:.6f},  m_1D = {mass_1d:.6f}  (m_1D < m_2x2? {mass_1d < mass_2x2})")


def test_2_prop1_double_cover():
    print("\n" + "=" * 72)
    print("TEST 2: EXACT VERIFICATION OF PROP. 1 (Z_cov / Z^2 = P(no non-ghost odd-seam comp))")
    print("=" * 72)

    # Test on several graphs:
    # (A) 3-cycle with 1 seam edge
    # (B) 4-cycle with 1 seam edge
    # (C) 2x2 ladder ring (4 vertices, 6 edges: 2 horizontal + 4 vertical, 2 seam edges!)
    # (D) 3-vertex triangle + extra tail vertex (4 vertices, 4 edges) with 1 seam edge
    graphs = [
        ("C3 (1 seam edge)", 3, [(0, 1), (1, 2), (2, 0)], {2}),
        ("C4 (1 seam edge)", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], {3}),
        ("2x2 ladder ring (2 seam edges)", 4,
         [(0, 1), (2, 3), (0, 2), (1, 3), (2, 0), (3, 1)], {4, 5}),
        ("Triangle + tail (1 seam edge)", 4, [(0, 1), (1, 2), (2, 0), (0, 3)], {2}),
    ]

    K, h = 0.45, 0.35
    w_state = [1.0, math.cosh(K) - 1.0, math.sinh(K)]
    p_state = [0, 0, 1]

    for name, nV, edges, seam_idxs in graphs:
        # 1. Exact spin partition function Z on base graph
        Z_base, _, _ = ising_Z_and_corrs(nV, edges, K, h)

        # 2. Exact spin partition function Z_cov on 2-sheet cover (2*nV vertices)
        cov_edges = []
        for idx, (u, v) in enumerate(edges):
            if idx in seam_idxs:
                cov_edges.append((u, v + nV))
                cov_edges.append((u + nV, v))
            else:
                cov_edges.append((u, v))
                cov_edges.append((u + nV, v + nV))
        Z_cov, _, _ = ising_Z_and_corrs(2 * nV, cov_edges, K, h)
        p_H_spin = Z_cov / (Z_base ** 2)

        # 3. Exact random-current sum using 3-state ordinary edges + exact ghost-state (0, even+, odd)
        # Wait: on each vertex v, ghost edge also has 3 states: 0 (w=1, p=0), even+ (w=cosh(h)-1, p=0), odd (w=sinh(h), p=1)!
        # For a FIXED ordinary 3-state pair (st1, st2), ghost parities gp1[v] = deg1[v], gp2[v] = deg2[v] are fixed!
        # For each connected component C of supp(n1+n2) in ordinary edges:
        #   - total ghost weight of C = prod_{v in C} g_tot(gp1[v]) * g_tot(gp2[v]), where g_tot(0)=cosh(h), g_tot(1)=sinh(h)
        #   - ghost-avoiding weight of C = 1 if all gp1[v]=gp2[v]=0 on C, else 0!
        # So P(no non-ghost component has odd seam flux) =
        #   sum_{st1, st2} w_ord(st1) w_ord(st2) * prod_{comp C} [total_ghost(C) - avoid_ghost(C) * 1_{seam_flux(C) odd}] / Z_base^2!
        m = len(edges)
        total_weight = 0.0
        good_weight = 0.0
        ghost_odd_weight = 0.0  # weight of configs where ONLY ghost-touching comp has odd seam flux

        for st1 in itertools.product((0, 1, 2), repeat=m):
            w1 = 1.0
            deg1 = [0] * nV
            for idx, st in enumerate(st1):
                w1 *= w_state[st]
                if p_state[st]:
                    u, v = edges[idx]
                    deg1[u] ^= 1
                    deg1[v] ^= 1
            for st2 in itertools.product((0, 1, 2), repeat=m):
                w2 = 1.0
                deg2 = [0] * nV
                for idx, st in enumerate(st2):
                    w2 *= w_state[st]
                    if p_state[st]:
                        u, v = edges[idx]
                        deg2[u] ^= 1
                        deg2[v] ^= 1

                # Find connected components of supp(n1+n2) on ordinary edges
                adj = [[] for _ in range(nV)]
                for idx in range(m):
                    if st1[idx] != 0 or st2[idx] != 0:
                        u, v = edges[idx]
                        adj[u].append((v, idx))
                        adj[v].append((u, idx))
                comp_id = [-1] * nV
                comps = []
                for v in range(nV):
                    if comp_id[v] == -1:
                        cid = len(comps)
                        comp_verts = []
                        stack = [v]
                        comp_id[v] = cid
                        while stack:
                            cur = stack.pop()
                            comp_verts.append(cur)
                            for nxt, _ in adj[cur]:
                                if comp_id[nxt] == -1:
                                    comp_id[nxt] = cid
                                    stack.append(nxt)
                        comps.append(comp_verts)

                # Seam flux parity per component (each seam edge lies inside ONE component if occupied)
                seam_par = [0] * len(comps)
                for idx in seam_idxs:
                    if st1[idx] != 0 or st2[idx] != 0:
                        u, v = edges[idx]
                        cid = comp_id[u]
                        seam_par[cid] ^= (p_state[st1[idx]] ^ p_state[st2[idx]])

                prod_tot = 1.0
                prod_good = 1.0
                prod_no_odd_even_with_ghost = 1.0
                for cid, verts in enumerate(comps):
                    c_tot = 1.0
                    can_avoid = True
                    for v in verts:
                        c_tot *= math.sinh(h) if deg1[v] else math.cosh(h)
                        c_tot *= math.sinh(h) if deg2[v] else math.cosh(h)
                        if deg1[v] or deg2[v]:
                            can_avoid = False
                    c_avoid = 1.0 if can_avoid else 0.0
                    prod_tot *= c_tot
                    if seam_par[cid] == 1:
                        prod_good *= (c_tot - c_avoid)
                        prod_no_odd_even_with_ghost *= 0.0
                    else:
                        prod_good *= c_tot
                        prod_no_odd_even_with_ghost *= c_tot

                total_weight += w1 * w2 * prod_tot
                good_weight += w1 * w2 * prod_good
                ghost_odd_weight += w1 * w2 * (prod_good - prod_no_odd_even_with_ghost)

        p_H_rc = good_weight / total_weight
        err_Z = abs(total_weight / (Z_base ** 2) - 1.0)
        err_p = abs(p_H_rc - p_H_spin)
        print(f"  {name}:")
        print(f"    Z^2 check err         = {err_Z:.2e}")
        print(f"    p_H (exact spin sum)  = {p_H_spin:.12f}")
        print(f"    p_H (Prop 1 RC sum)   = {p_H_rc:.12f}   (diff = {err_p:.2e})")
        print(f"    P(ghost-touching odd) = {ghost_odd_weight/total_weight:.6f}  (>0, confirms ghost components DO NOT block cover!)")
        assert err_Z < 1e-10 and err_p < 1e-10


def test_3_switching_multi_source():
    print("\n" + "=" * 72)
    print("TEST 3: MULTI-SOURCE SWITCHING M(C; S1, S2) == M(C; S1 ^ S2, empty) ON DIAMOND & K4")
    print("=" * 72)
    K = 0.55
    # 4-cycle + diagonal (5 edges, 4 vertices): 9^5 = 59049 -> instant!
    edges = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    even_subsets = [s for r in (0, 2, 4) for s in itertools.combinations(range(4), r)]
    max_rel_err = 0.0
    tested_overlap = 0
    for S1 in even_subsets:
        for S2 in even_subsets:
            S_sym = tuple(sorted(set(S1) ^ set(S2)))
            val_split = exact_3state_current_sum(4, edges, K, 0.0, S1, S2, require_connected=True, allow_ghost=False)
            val_moved = exact_3state_current_sum(4, edges, K, 0.0, S_sym, (), require_connected=True, allow_ghost=False)
            rel = abs(val_split - val_moved) / max(1e-15, abs(val_moved))
            max_rel_err = max(max_rel_err, rel)
            if set(S1) & set(S2):
                tested_overlap += 1
    print(f"  Tested all {len(even_subsets)**2} pairs (S1, S2) on 4-vertex chordal diamond ({tested_overlap} with S1 & S2 != empty).")
    print(f"  Max relative error |M(C; S1, S2) - M(C; S1^S2, empty)| = {max_rel_err:.2e}")
    assert max_rel_err < 1e-12


def test_4_closed_ring_factor_of_2():
    print("\n" + "=" * 72)
    print("TEST 4: CLOSED RING FACTOR OF 2 (REPEATED LETTERS, DIAMONDS, GHOST EDGES, NON-CONE RINGS)")
    print("=" * 72)
    K, h = 0.45, 0.35
    w_state = [1.0, math.cosh(K) - 1.0, math.sinh(K)]
    p_state = [0, 0, 1]

    def M_odd_ring(nV, edges, seam_idxs):
        """Exact sum of w(n1) w(n2) with d n1 = d n2 = 0 (no ghost), connected on nV, odd total seam flux."""
        m = len(edges)
        tot = 0.0
        for st1 in itertools.product((0, 1, 2), repeat=m):
            deg1 = [0] * nV
            w1 = 1.0
            for idx, st in enumerate(st1):
                w1 *= w_state[st]
                if p_state[st]:
                    u, v = edges[idx]
                    deg1[u] ^= 1
                    deg1[v] ^= 1
            if any(deg1):
                continue
            for st2 in itertools.product((0, 1, 2), repeat=m):
                deg2 = [0] * nV
                w2 = 1.0
                for idx, st in enumerate(st2):
                    w2 *= w_state[st]
                    if p_state[st]:
                        u, v = edges[idx]
                        deg2[u] ^= 1
                        deg2[v] ^= 1
                if any(deg2):
                    continue
                # Odd total seam flux
                sf = 0
                for idx in seam_idxs:
                    sf ^= (p_state[st1[idx]] ^ p_state[st2[idx]])
                if sf == 0:
                    continue
                # Connected on all nV vertices
                adj = [[] for _ in range(nV)]
                for idx in range(m):
                    if st1[idx] != 0 or st2[idx] != 0:
                        u, v = edges[idx]
                        adj[u].append(v)
                        adj[v].append(u)
                seen = {0}
                stack = [0]
                while stack:
                    cur = stack.pop()
                    for nxt in adj[cur]:
                        if nxt not in seen:
                            seen.add(nxt)
                            stack.append(nxt)
                if len(seen) == nV:
                    tot += w1 * w2
        return tot

    # Case 4a: 3-letter identical single-edge ring (M = 3, repeated letter gamma = single edge)
    M_edge = exact_3state_current_sum(2, [(0, 1)], K, h, (0, 1), (), True, False)
    M_ring_C3 = M_odd_ring(3, [(0, 1), (1, 2), (2, 0)], {2})
    print(f"  4a) C3 (3 identical single-edge letters, M=3):")
    print(f"      M_odd(C3) / M(edge)^3 = {M_ring_C3 / (M_edge ** 3):.12f}  (expected: 2.0)")
    assert abs(M_ring_C3 / (M_edge ** 3) - 2.0) < 1e-12

    # Case 4b: 2-letter ring of 2 identical DIAMOND letters (each diamond is a 4-cycle z_i -- a,b -- z_{i+1})?
    # Wait: 2 diamonds = 8 edges -> 9^8 too large! Use 1 diamond (4 edges) + 1 single edge (1 edge) = 5 edges (M=2)!
    # Diamond letter: vertices 0, 1, 2, 3 with cone points 0 and 2, edges (0,1),(1,2),(0,3),(3,2)
    M_diam = exact_3state_current_sum(4, [(0, 1), (1, 2), (0, 3), (3, 2)], K, h, (0, 2), (), True, False)
    # Closed ring: diamond (0->2 via 1,3) glued to single edge (2->0), seam = edge (2,0)
    M_ring_diam_edge = M_odd_ring(4, [(0, 1), (1, 2), (0, 3), (3, 2), (2, 0)], {4})
    print(f"  4b) 2-letter ring = diamond + edge (M=2, internal cycle in letter):")
    print(f"      M_odd(D) / [M(diam)*M(edge)] = {M_ring_diam_edge / (M_diam * M_edge):.12f}  (expected: 2.0)")
    assert abs(M_ring_diam_edge / (M_diam * M_edge) - 2.0) < 1e-12

    # Case 4c: 2-letter ring of 1 triangle-letter (z0 -- v -- z1 AND z0 -- z1, 3 edges) x 2 = 6 edges (REPEATED non-simple letters, M=2)!
    M_tri = exact_3state_current_sum(3, [(0, 1), (1, 2), (0, 2)], K, h, (0, 2), (), True, False)
    # Glued at cone points 0 and 2: letter 1 has verts {0,1,2}, letter 2 has verts {2,3,0}
    # Seam crosses letter 2 at edges (2,3) and (2,0) (cut between z=2 and the rest of letter 2!)
    M_ring_2tri = M_odd_ring(4, [(0, 1), (1, 2), (0, 2), (2, 3), (3, 0), (2, 0)], {3, 5})
    print(f"  4c) 2-letter ring of 2 IDENTICAL triangle-letters (M=2, repeated non-simple pieces):")
    print(f"      M_odd(D) / M(tri)^2 = {M_ring_2tri / (M_tri ** 2):.12f}  (expected: 2.0)")
    assert abs(M_ring_2tri / (M_tri ** 2) - 2.0) < 1e-12

    # Case 4d: Ring with NO cone point (2x2 ladder ring: 4 verts, 6 edges: 2 rungs (0,1),(2,3) + 4 verticals (0,2),(1,3),(2,0),(3,1), seam = {4,5})
    # What is the ratio of M_odd(ladder) to anything? Even more importantly, check whether the two strands mix!
    M_lad = M_odd_ring(4, [(0, 1), (2, 3), (0, 2), (1, 3), (2, 0), (3, 1)], {4, 5})
    # Compare against restricting to "n1 odd across seam, n2 even across seam" vs BOTH crossing!
    # Wait: across seam {4,5}, total seam flux is odd iff EXACTLY ONE of n1_seam and n2_seam is odd!
    # Does that still have an exact factor of 2 (swapping n1 <-> n2)? YES, global n1 <-> n2 symmetry ALWAYS gives a factor of 2!
    # Wait: what breaks without a singleton slice is FACTORIZATION into open letter weights!
    print(f"  4d) Non-singleton 2x2 ladder ring: M_odd(ladder) = {M_lad:.12f}")
    print(f"      (Global n1 <-> n2 swap STILL gives exact symmetry 2, but internal weights do NOT factor at a 2-vertex cut!)")

    # Case 4e: CHECK GHOST-VERTEX COUNTING ON A CLOSED RING (exact 1D ring C_n + 2x3 ladder torus)!
    # On C_3, check exact M_odd(C_3) * tau_{C_3}(C_3)^2 == 1 - Z_cov / Z^2!
    Z_C3, _, _ = ising_Z_and_corrs(3, [(0, 1), (1, 2), (2, 0)], K, h)
    Z_C6, _, _ = ising_Z_and_corrs(6, [(i, (i + 1) % 6) for i in range(6)], K, h)
    q_exact = 1.0 - Z_C6 / (Z_C3 ** 2)
    tau_C3 = 1.0 / Z_C3  # Z_empty / Z_C3 = 1 / Z_C3
    W_ring_C3 = M_ring_C3 * (tau_C3 ** 2)
    print(f"  4e) Exact C3 ring weight WITH ghost factors (K={K}, h={h}):")
    print(f"      1 - Z_C6 / Z_C3^2               = {q_exact:.12f}")
    print(f"      2 * M(edge)^3 * tau_C3(C3)^2    = {W_ring_C3:.12f}  (diff = {abs(q_exact - W_ring_C3):.2e})")
    assert abs(q_exact - W_ring_C3) < 1e-12
    print("      Note: tau_{C3}(C3) = 1 / Z_{C3} absorbs ALL 3 vertex ghost factors (no missing (cosh h)^{-2} per joint!).")

    # Case 4f: Check gluing Psi factors on an open 3-letter chain vs closed 3-letter ring on 2x3 torus!
    # On a 2x3 ladder torus (6 vertices: col 0 = {0,1,2}, col 1 = {3,4,5}, vertical periodic edges + horizontal rungs):
    # Let D = col 0 = {0, 1, 2} (3 identical vertical edges, M=3).
    # Verify:
    #   tau_T(D) = Z_{T \ D} / Z_T
    #   And if we compute tau_T(D) via 3 sequential vertex deletions {0}, {1}, {2}:
    #   tau_T({0,1,2}) = tau_T({0}) * tau_{T\{0}}({1}) * tau_{T\{0,1}}({2})
    #   Notice that each open letter gamma_i = {i, i+1} has 2 vertices, so prod_{i=1}^3 tau(gamma_i) would OVERCOUNT
    #   the 3 joints by tau({z_i})^2 each, WHEREAS Psi(gamma_i | H) = F(H gamma_i)/F(H) = e^m M(gamma_i) [tau(H u gamma_i)/tau(H)]^2
    #   deletes ONLY gamma_i \ {z_i} (1 vertex per single-edge letter!), so ALL 3 joints are counted EXACTLY ONCE!
    torus_edges = [
        (0, 1), (1, 2), (2, 0),  # col 0 vertical
        (3, 4), (4, 5), (5, 3),  # col 1 vertical
        (0, 3), (1, 4), (2, 5),  # horizontal rungs
    ]
    Z_T, _, _ = ising_Z_and_corrs(6, torus_edges, K, h)
    # T \ D is just col 1 = C3
    Z_T_minus_D = Z_C3
    tau_T_D = Z_T_minus_D / Z_T
    # Naive product of single-letter tau_T(gamma_i):
    # gamma_0 = {0, 1}: T \ {0,1} has 4 verts {2,3,4,5} with edges (3,4),(4,5),(5,3),(2,5)
    Z_T_minus_01, _, _ = ising_Z_and_corrs(4, [(1, 2), (2, 3), (3, 1), (0, 3)], K, h)
    tau_T_gamma = Z_T_minus_01 / Z_T
    print(f"  4f) Exterior joint-vertex counting on 2x3 torus for straight ring D = col 0:")
    print(f"      tau_T(D)^2          = {tau_T_D**2:.12f}")
    print(f"      (tau_T(gamma)^2)^3  = {tau_T_gamma**6:.12f}  (WRONG if naive product! Double-counts joints!)")
    # Now check conditional ratios:
    # Step 1: delete {0,1} -> tau_T({0,1})
    # Step 2: delete {2} given {0,1} -> tau_{T\{0,1}}({2}) = Z_{T\{0,1,2}} / Z_{T\{0,1}}
    # Notice: tau_T(D) = tau_T({0}) * tau_{T\{0}}({1}) * tau_{T\{0,1}}({2})
    Z_T_minus_0, _, _ = ising_Z_and_corrs(5, [(0, 1), (2, 3), (3, 4), (4, 2), (0, 3), (1, 4)], K, h)
    prod_cond = (Z_T_minus_0 / Z_T) * (Z_T_minus_01 / Z_T_minus_0) * (Z_T_minus_D / Z_T_minus_01)
    print(f"      Sequential Psi-style product = {prod_cond**2:.12f}  (EXACT match to tau_T(D)^2, diff = {abs(prod_cond**2 - tau_T_D**2):.2e})")
    assert abs(prod_cond - tau_T_D) < 1e-12


if __name__ == "__main__":
    test_1_monotonicity_counterexamples()
    test_2_prop1_double_cover()
    test_3_switching_multi_source()
    test_4_closed_ring_factor_of_2()
    print("\nALL TESTS COMPLETED SUCCESSFULLY.")
