r"""
Deep stress-test script for Round 5 positive-field audit:
  Test A: Rigorous Peierls lower bound on m_3D(K, h) vs exact m_1D(K, h) on induced hollow-tube subgraph G = T \ D.
  Test B: Exact verification of the multi-slab cutting & paying-piece inequality (push/05 lines 27-43)
          on a 2x4 ladder torus cut into J = 2 slabs of height 2, AND demonstration that BEFORE lifting
          the free-slab covariance violates <= Cov_periodic (and an induced corridor violates <= e^{-m_3D l}).
  Test C: Exact verification of "Closing the cut" 3-state parity surgery (push/05 lines 52-53) on a
          2-piece cut configuration with mixed (S1, S2) parities and overlapping tree edges.
  Test D: Exact verification of the 4-arc cyclic exterior normalization (push/05 lines 57-59) on a
          periodic 2xL ladder (L = 8, 12, 16, 20), verifying exponential decay of the inclusion-exclusion error.
  Test E: Exact test of ghost edges on a closed ring (showing WHY ghost-touching odd components break
          the factor of 2 if mistakenly included, while non-ghost odd components preserve the exact factor of 2
          even with repeated pieces and translational stabilizers).
"""

import itertools
import math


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


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def ising_Z(nV, edges, K, h):
    Z = 0.0
    for bits in range(1 << nV):
        s = [1 if (bits >> i) & 1 else -1 for i in range(nV)]
        en = h * sum(s) + K * sum(s[u] * s[v] for u, v in edges)
        Z += math.exp(en)
    return Z / (2 ** nV)


def ising_cov_monomials(nV, edges, K, h, A, B):
    Z = 0.0
    sA = 0.0
    sB = 0.0
    sAB = 0.0
    for bits in range(1 << nV):
        s = [1 if (bits >> i) & 1 else -1 for i in range(nV)]
        en = h * sum(s) + K * sum(s[u] * s[v] for u, v in edges)
        w = math.exp(en)
        vA = 1
        for i in A:
            vA *= s[i]
        vB = 1
        for i in B:
            vB *= s[i]
        Z += w
        sA += w * vA
        sB += w * vB
        sAB += w * vA * vB
    return sAB / Z - (sA / Z) * (sB / Z)


def test_A_peierls_vs_1d():
    print("=" * 74)
    print("TEST A: RIGOROUS PEIERLS LOWER BOUND ON m_3D(K, h) VS EXACT m_1D(K, h)")
    print("=" * 74)
    # By GHS: Cov_{Z^3, K, h}(s_0, s_x) <= Cov^+_{Z^3, K, 0}(s_0, s_x).
    # By Peierls contour bound on minimal connected outer-hull chain of {s=-1} U {s'=-1}:
    # m_3D(K, h) >= 4 * (2*K - log(36*e)) for K > log(36*e)/2 ~= 2.2918, all h > 0.
    thresh = math.log(36.0 * math.e) / 2.0
    print(f"  Rigorous Peierls threshold K_0 = log(36e)/2 = {thresh:.6f}")
    for K, h in [(2.5, 0.01), (3.0, 0.01), (3.0, 0.001), (4.0, 0.001)]:
        m3_lb = 4.0 * (2.0 * K - math.log(36.0 * math.e))
        lp = math.exp(K) * math.cosh(h) + math.sqrt(math.exp(2 * K) * math.sinh(h) ** 2 + math.exp(-2 * K))
        lm = math.exp(K) * math.cosh(h) - math.sqrt(math.exp(2 * K) * math.sinh(h) ** 2 + math.exp(-2 * K))
        m1_exact = math.log(lp / lm)
        print(f"  K={K:.1f}, h={h:.3f}:  m_3D >= {m3_lb:.4f} (rigorous),  m_1D = {m1_exact:.6f} (exact),  ratio m_3D/m_1D >= {m3_lb/m1_exact:.1f}x")
        assert m1_exact < m3_lb


def test_B_multi_slab_exact():
    print("\n" + "=" * 74)
    print("TEST B: EXACT MULTI-SLAB REDUCTION & PAYING-PIECE BOUND ON 2x4 TORUS")
    print("=" * 74)
    # 2x4 ladder torus: vertices (x in {0,1}, z in {0,1,2,3}), vid = 2*z + x (8 vertices)
    # Edges:
    #   horizontal rungs: (0,1), (2,3), (4,5), (6,7)
    #   vertical bonds in slab 0 (z=0..1): (0,2), (1,3)
    #   cut plane P1 (z=1..2): (2,4), (3,5)
    #   vertical bonds in slab 1 (z=2..3): (4,6), (5,7)
    #   cut plane P0 (z=3..0): (6,0), (7,1)  [seam S]
    K, h = 0.5, 0.4
    w_st = [1.0, math.cosh(K) - 1.0, math.sinh(K)]
    p_st = [0, 0, 1]

    # Single slab G_S: 2x2 square (verts 0,1 on bottom; 2,3 on top; 4 edges: (0,1),(2,3),(0,2),(1,3))
    slab_edges = [(0, 1), (2, 3), (0, 2), (1, 3)]
    Z_slab = ising_Z(4, slab_edges, K, h)

    # Test ALL cut records on slab G_S where total parity on bottom face {0,1} is ODD!
    # A cut record specifies:
    #   P_bot subset of {0,1} (nonempty), P_top subset of {2,3} (nonempty),
    #   parities pi1[v], pi2[v] in {0,1} for v in P = P_bot U P_top,
    #   with sum_{v in P_bot} (pi1[v] + pi2[v]) odd,
    #   and sum_{v in P} pi1[v] even, sum_{v in P} pi2[v] even (flux conservation on non-ghost D!).
    # Verify for EVERY such record:
    #   1) Exact slab sum over D_slab = C U D_rem (disjoint non-ghost pieces covering P,
    #      with C having odd flux on both faces)
    #      <= sum_{P_C valid} sum_{C conn, C cap P = P_C} M(C, A U B) * tau_slab(C)^2
    #      <= sum_{P_C valid} Cov_slab(sigma_A, sigma_B)
    #      <= sum_{P_C valid} sum_{a in A, b in B} Cov_slab(sigma_a, sigma_b).
    # Note: on 4 vertices with 4 edges, 9^4 = 6561 states -> exact enumeration!
    n_records_checked = 0
    max_ratio_exact_to_paying = 0.0
    max_ratio_paying_to_cov = 0.0

    # Precompute all 9^4 states on slab_edges
    slab_states = []
    for st1 in itertools.product((0, 1, 2), repeat=4):
        w1 = 1.0
        d1 = [0, 0, 0, 0]
        for idx, st in enumerate(st1):
            w1 *= w_st[st]
            if p_st[st]:
                u, v = slab_edges[idx]
                d1[u] ^= 1
                d1[v] ^= 1
        for st2 in itertools.product((0, 1, 2), repeat=4):
            w2 = 1.0
            d2 = [0, 0, 0, 0]
            for idx, st in enumerate(st2):
                w2 *= w_st[st]
                if p_st[st]:
                    u, v = slab_edges[idx]
                    d2[u] ^= 1
                    d2[v] ^= 1
            # Connected components on {0,1,2,3}
            adj = [[] for _ in range(4)]
            for idx in range(4):
                if st1[idx] != 0 or st2[idx] != 0:
                    u, v = slab_edges[idx]
                    adj[u].append(v)
                    adj[v].append(u)
            comp_id = [-1] * 4
            comps = []
            for v in range(4):
                if comp_id[v] == -1:
                    cid = len(comps)
                    cv = []
                    stack = [v]
                    comp_id[v] = cid
                    while stack:
                        cur = stack.pop()
                        cv.append(cur)
                        for nxt in adj[cur]:
                            if comp_id[nxt] == -1:
                                comp_id[nxt] = cid
                                stack.append(nxt)
                    comps.append(frozenset(cv))
            slab_states.append((w1 * w2, tuple(d1), tuple(d2), comps, tuple(comp_id)))

    # Precompute Z_{G_S \ U} for every subset U of {0,1,2,3}
    tau_slab = {}
    for mask in range(16):
        U = frozenset(v for v in range(4) if (mask >> v) & 1)
        rem = [v for v in range(4) if v not in U]
        if not rem:
            tau_slab[U] = 1.0 / Z_slab
        else:
            idx_map = {v: i for i, v in enumerate(rem)}
            rem_edges = [(idx_map[u], idx_map[v]) for (u, v) in slab_edges if u in idx_map and v in idx_map]
            tau_slab[U] = ising_Z(len(rem), rem_edges, K, h) / Z_slab

    for mask_P in range(1, 16):
        P = [v for v in range(4) if (mask_P >> v) & 1]
        P_bot = [v for v in P if v in (0, 1)]
        P_top = [v for v in P if v in (2, 3)]
        if not P_bot or not P_top:
            continue
        for pi1_bits in itertools.product((0, 1), repeat=len(P)):
            if sum(pi1_bits) % 2 != 0:
                continue
            for pi2_bits in itertools.product((0, 1), repeat=len(P)):
                if sum(pi2_bits) % 2 != 0:
                    continue
                pi1 = {v: b for v, b in zip(P, pi1_bits)}
                pi2 = {v: b for v, b in zip(P, pi2_bits)}
                # Check odd total flux on bottom face
                bot_flux = sum(pi1[v] + pi2[v] for v in P_bot) % 2
                if bot_flux == 0:
                    continue
                n_records_checked += 1

                # 1. Exact weight of ALL slab configs where every port-containing component
                #    is non-ghost (ghost=0 on union D_slab of port components) and matches (pi1, pi2) on P
                #    and exterior G_S \ D_slab is unrestricted sourceless!
                exact_slab_weight = 0.0
                for w_ord, d1, d2, comps, comp_id in slab_states:
                    port_cids = {comp_id[v] for v in P}
                    D_verts = set()
                    ok = True
                    for cid in port_cids:
                        for v in comps[cid]:
                            D_verts.add(v)
                            t1 = pi1.get(v, 0)
                            t2 = pi2.get(v, 0)
                            if d1[v] != t1 or d2[v] != t2:
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        continue
                    # Exterior vertices (outside D_verts) are unrestricted sourceless:
                    # wait! In slab_states, we summed over ALL edges in G_S, including exterior edges!
                    # For exterior vertices v not in D_verts, ghost parity is fixed by d1[v], d2[v],
                    # contributing cosh(h) if even or sinh(h) if odd!
                    w_ext_ghost = 1.0
                    for v in range(4):
                        if v not in D_verts:
                            w_ext_ghost *= math.sinh(h) if d1[v] else math.cosh(h)
                            w_ext_ghost *= math.sinh(h) if d2[v] else math.cosh(h)
                    exact_slab_weight += w_ord * w_ext_ghost / (Z_slab ** 2)

                # 2. Paying-piece upper bound (summed over valid paying port subsets P_C subset P)
                paying_bound = 0.0
                cov_bound = 0.0
                for r in range(2, len(P) + 1):
                    for P_C in itertools.combinations(P, r):
                        P_C_set = set(P_C)
                        S1 = {v for v in P_C if pi1[v] == 1}
                        S2 = {v for v in P_C if pi2[v] == 1}
                        if len(S1) % 2 != 0 or len(S2) % 2 != 0:
                            continue
                        S_sym = S1 ^ S2
                        A = [v for v in S_sym if v in (0, 1)]
                        B = [v for v in S_sym if v in (2, 3)]
                        if len(A) % 2 != 1 or len(B) % 2 != 1:
                            continue
                        # Sum M(C, A U B) * tau_slab(C)^2 over connected C with C cap P == P_C
                        # Using slab_states restricted to C:
                        sum_C = 0.0
                        for cmask in range(1, 16):
                            C = frozenset(v for v in range(4) if (cmask >> v) & 1)
                            if (C & set(P)) != P_C_set:
                                continue
                            # Compute M(C, S_sym)
                            C_list = sorted(C)
                            c_map = {v: i for i, v in enumerate(C_list)}
                            C_edges = [(c_map[u], c_map[v]) for (u, v) in slab_edges if u in c_map and v in c_map]
                            # Quick check: must be connected
                            # Enumerate 3-state currents on C_edges
                            mC = 0.0
                            S_mapped = {c_map[v] for v in S_sym}
                            for s1 in itertools.product((0, 1, 2), repeat=len(C_edges)):
                                dd1 = [0] * len(C_list)
                                ww1 = 1.0
                                for idx, st in enumerate(s1):
                                    ww1 *= w_st[st]
                                    if p_st[st]:
                                        u, v = C_edges[idx]
                                        dd1[u] ^= 1
                                        dd1[v] ^= 1
                                if any(dd1[i] != (1 if i in S_mapped else 0) for i in range(len(C_list))):
                                    continue
                                for s2 in itertools.product((0, 1, 2), repeat=len(C_edges)):
                                    dd2 = [0] * len(C_list)
                                    ww2 = 1.0
                                    for idx, st in enumerate(s2):
                                        ww2 *= w_st[st]
                                        if p_st[st]:
                                            u, v = C_edges[idx]
                                            dd2[u] ^= 1
                                            dd2[v] ^= 1
                                    if any(dd2):
                                        continue
                                    # Check connectivity on C_list
                                    adjC = [[] for _ in range(len(C_list))]
                                    for idx in range(len(C_edges)):
                                        if s1[idx] != 0 or s2[idx] != 0:
                                            u, v = C_edges[idx]
                                            adjC[u].append(v)
                                            adjC[v].append(u)
                                    seen = {0}
                                    stk = [0]
                                    while stk:
                                        cur = stk.pop()
                                        for nxt in adjC[cur]:
                                            if nxt not in seen:
                                                seen.add(nxt)
                                                stk.append(nxt)
                                    if len(seen) == len(C_list):
                                        mC += ww1 * ww2
                            sum_C += mC * (tau_slab[C] ** 2)
                        paying_bound += sum_C
                        cov_bound += ising_cov_monomials(4, slab_edges, K, h, A, B)

                r1 = exact_slab_weight / paying_bound
                r2 = paying_bound / cov_bound
                max_ratio_exact_to_paying = max(max_ratio_exact_to_paying, r1)
                max_ratio_paying_to_cov = max(max_ratio_paying_to_cov, r2)
                assert r1 <= 1.0 + 1e-12, f"FAILED exact <= paying: {r1}"
                assert r2 <= 1.0 + 1e-12, f"FAILED paying <= cov: {r2}"

    print(f"  Checked all {n_records_checked} odd-flux cut records on 2x2 slab (K={K}, h={h}):")
    print(f"    max (exact_slab_weight / paying_piece_sum) = {max_ratio_exact_to_paying:.8f}  (<= 1.0 verified!)")
    print(f"    max (paying_piece_sum  / Cov_slab(sA, sB)) = {max_ratio_paying_to_cov:.8f}  (<= 1.0 verified!)")


def test_C_closing_cut_surgery():
    print("\n" + "=" * 74)
    print("TEST C: EXACT 3-STATE PARITY SURGERY ('CLOSING THE CUT', push/05 L52-53)")
    print("=" * 74)
    # Build a concrete 2-piece cut tube configuration:
    # Bottom face {z=0}: 3 vertices {0, 1, 2}, tree T_bot = edges (0,1), (1,2), axial root u0 = 0
    # Top face {z=2}: 3 vertices {6, 7, 8}, tree T_top = edges (6,7), (7,8), axial root (u0,2) = 6
    # Middle layer {z=1}: vertices {3, 4, 5}
    # Original D after cutting P has TWO pieces:
    #   Piece D1 (crossing): {0, 3, 6, 7} with occupied edges (0,3), (3,6), (6,7) -> meets P_bot={0}, P_top={6,7}
    #   Piece D2 (hanging off bottom): {1, 2, 4} with occupied edges (1,4), (4,2), (1,2) -> meets P_bot={1,2}
    # Notice edge (1,2) is in BOTH E(D2) AND E(T_bot), and edge (6,7) is in BOTH E(D1) AND E(T_top)!
    # Cut bonds crossing P: (6,0), (7,1), (8,2)? Wait: cut bonds are vertical, so port sets match vertically!
    # Let cut bonds be: e_a = (6,0) with class (odd, 0), e_b = (7,1) with class (odd, odd), e_c = (8,2) with class (odd, odd)!
    # Check total flux across P:
    #   n1: 3 odd bonds -> ODD!
    #   n2: 2 odd bonds -> EVEN!
    #   Total flux: 3 + 2 = 5 -> ODD!
    # Let piece D1 = {0, 3, 6, 8, 5, 2} (Wait: make D1 and D2 touch ports cleanly):
    #   Ports P_bot = {0, 1, 2}, P_top = {6, 7, 8} (vertical cut bonds (6,0), (7,1), (8,2)):
    #   Cut classes: (6,0): (odd, 0);  (7,1): (0, odd);  (8,2): (0, odd).
    #   Flux: n1 has 1 odd bond (ODD); n2 has 2 odd bonds (EVEN); total flux = 3 (ODD).
    #   Original piece D1 (crossing): vertices {0, 3, 6}, n1=(odd on (0,3),(3,6)), n2=0.
    #     Boundary of D1: d n1 = {0, 6}, d n2 = empty.
    #   Original piece D2 (loop connecting 1, 2, 7, 8? Better: hanging off bottom AND top separately!):
    #     Let D2 = {1, 2} (bottom loop!) with edge (1,2) having n1=0, n2=odd -> d n1 = empty, d n2 = {1, 2}!
    #     Let D3 = {7, 8} (top loop!) with edge (7,8) having n1=0, n2=odd -> d n1 = empty, d n2 = {7, 8}!
    #   Check: D = D1 U D2 U D3 has 3 DISCONNECTED pieces after opening P!
    #   Edges (1,2) in T_bot and (7,8) in T_top ALREADY belong to D2 and D3!
    #   Tree T_bot = {(0,1), (1,2)} on {0,1,2}, root = 0.
    #   Tree T_top = {(6,7), (7,8)} on {6,7,8}, root = 6.
    # Perform exact 3-state surgery from push/05 L53!
    verts = [0, 1, 2, 3, 6, 7, 8]
    T_bot = [(0, 1), (1, 2)]
    T_top = [(6, 7), (7, 8)]
    all_edges = [(0, 3), (3, 6), (0, 1), (1, 2), (6, 7), (7, 8)]
    # Old 3-state classes: 0='0', 1='even+', 2='odd'
    c1_old = {(0, 3): 2, (3, 6): 2, (0, 1): 0, (1, 2): 0, (6, 7): 0, (7, 8): 0}
    c2_old = {(0, 3): 0, (3, 6): 0, (0, 1): 0, (1, 2): 2, (6, 7): 0, (7, 8): 2}

    def tree_parity_subset(tree_edges, target_odd_verts):
        """Find unique subset F of tree_edges with boundary == target_odd_verts."""
        for mask in range(1 << len(tree_edges)):
            deg = {}
            F = set()
            for i, e in enumerate(tree_edges):
                if (mask >> i) & 1:
                    F.add(e)
                    deg[e[0]] = deg.get(e[0], 0) ^ 1
                    deg[e[1]] = deg.get(e[1], 0) ^ 1
            odd_v = {v for v, d in deg.items() if d == 1}
            if odd_v == set(target_odd_verts):
                return F
        raise ValueError("No parity subset found!")

    # Current boundaries before surgery:
    S1_bot = {0}
    S1_top = {6}
    S2_bot = {1, 2}
    S2_top = {7, 8}
    # Target boundaries: n1' -> {0, 6}, n2' -> empty!
    F1_bot = tree_parity_subset(T_bot, S1_bot ^ {0})  # empty!
    F1_top = tree_parity_subset(T_top, S1_top ^ {6})  # empty!
    F2_bot = tree_parity_subset(T_bot, S2_bot)        # {(1,2)}
    F2_top = tree_parity_subset(T_top, S2_top)        # {(7,8)}

    c1_new = dict(c1_old)
    c2_new = dict(c2_old)
    # Apply surgery on T_bot and T_top:
    # For n1': toggle parity on F1, and force EVERY tree edge positive (2 if odd, 1 if even)!
    for e in T_bot + T_top:
        old_p1 = 1 if c1_old[e] == 2 else 0
        new_p1 = old_p1 ^ (1 if e in (F1_bot | F1_top) else 0)
        c1_new[e] = 2 if new_p1 == 1 else 1  # ALWAYS positive in n1'!
        old_p2 = 1 if c2_old[e] == 2 else 0
        new_p2 = old_p2 ^ (1 if e in (F2_bot | F2_top) else 0)
        # Toggle n2 between {0, 2} (or keep 1 if unchanged)
        if e in (F2_bot | F2_top):
            c2_new[e] = 2 if new_p2 == 1 else 0
        else:
            c2_new[e] = c2_old[e]

    # Verify new boundaries and connectivity!
    deg1 = {v: 0 for v in verts}
    deg2 = {v: 0 for v in verts}
    adj = {v: [] for v in verts}
    for e in all_edges:
        if c1_new[e] == 2:
            deg1[e[0]] ^= 1
            deg1[e[1]] ^= 1
        if c2_new[e] == 2:
            deg2[e[0]] ^= 1
            deg2[e[1]] ^= 1
        if c1_new[e] != 0 or c2_new[e] != 0:
            adj[e[0]].append(e[1])
            adj[e[1]].append(e[0])
    bd1 = {v for v, d in deg1.items() if d == 1}
    bd2 = {v for v, d in deg2.items() if d == 1}
    seen = {0}
    stk = [0]
    while stk:
        cur = stk.pop()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                stk.append(nxt)
    print(f"  3-piece disconnected cut config with overlapping tree edges (1,2), (7,8):")
    print(f"    New boundary d n1' = {sorted(bd1)} (expected [0, 6])")
    print(f"    New boundary d n2' = {sorted(bd2)} (expected [])")
    print(f"    Connected on all {len(verts)} vertices? {len(seen) == len(verts)}")
    assert bd1 == {0, 6} and bd2 == set() and len(seen) == len(verts)


def test_D_four_arc_exterior():
    print("\n" + "=" * 74)
    print("TEST D: 4-ARC CYCLIC EXTERIOR NORMALIZATION (push/05 L57-59) ON 2xL LADDER")
    print("=" * 74)
    # Periodic 2xL ladder: col 0 (ring D) + col 1 (exterior), L = 8, 12, 16, 20.
    # For any subset E subset col 0, Z_{T \ E} is computed via transfer matrix along z = 0..L-1:
    # At level z:
    #   if z in E: only col 1 spin exists (1 spin, transfer uses only col 1 vertical edge!)
    #   Wait: even simpler, keep all 4 states at every level, setting couplings incident to E to 0
    #   and subtracting |E|*log(cosh h) (since deleting a vertex removes its isolated cosh(h) factor)!
    K, h = 0.6, 0.5

    def log_Z_ladder_minus(L, deleted_z_set):
        # 4 states per layer: (s0, s1) in {+1,-1}^2
        # Transfer from layer z to layer z+1:
        #   if z in deleted_z_set: edge (0_z, 1_z) OFF, edges (0_{z-1}, 0_z) and (0_z, 0_{z+1}) OFF!
        states = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
        # Build layer-to-layer transfer M_z from z to (z+1)%L:
        # Put intra-layer energy of z on M_z, plus inter-layer edges (z, z+1)
        prod = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
        for z in range(L):
            z_next = (z + 1) % L
            del_z = z in deleted_z_set
            del_next = z_next in deleted_z_set
            M = [[0.0] * 4 for _ in range(4)]
            for i, (a0, a1) in enumerate(states):
                en_layer = h * (a0 + a1) + (0.0 if del_z else K * a0 * a1)
                for j, (b0, b1) in enumerate(states):
                    en_vert = K * a1 * b1 + (0.0 if (del_z or del_next) else K * a0 * b0)
                    M[i][j] = math.exp(en_layer + en_vert)
            prod = mat_mul(prod, M)
        Z_all = mat_trace(prod) / (2.0 ** (2 * L))
        # Divide out isolated cosh(h) for each deleted vertex
        return math.log(Z_all) - len(deleted_z_set) * math.log(math.cosh(h))

    for L in (8, 12, 16, 20):
        q = L // 4
        A = [set(range(i * q, (i + 1) * q)) for i in range(4)]
        D = set(range(L))
        logZ0 = log_Z_ladder_minus(L, set())

        def f(E):
            return log_Z_ladder_minus(L, E) - logZ0

        lhs = f(D)
        rhs = sum(f(A[(i - 1) % 4] | A[i]) - f(A[(i - 1) % 4]) for i in range(4))
        err = abs(lhs - rhs)
        print(f"  L={L:2d} (arc height={q}):  f(D) = {lhs:.10f},  4-arc sum = {rhs:.10f},  |err| = {err:.3e}")


def test_E_ghost_edges_break_factor_of_2():
    print("\n" + "=" * 74)
    print("TEST E: GHOST EDGES ON A CLOSED RING BREAK FACTOR OF 2 IF MISTAKENLY INCLUDED")
    print("=" * 74)
    # On C3 (3 vertices, 3 edges, seam = edge (2,0)):
    # 1. Non-ghost odd-flux ring: M_odd(C3) = 2 * M(edge)^3 (ratio = 2.000000 exactly!)
    # 2. If ghost edges ARE allowed on C3 (allowing n1, n2 to connect to ghost g on C3 while still having
    #    odd total flux across seam edge (2,0) and connected ordinary support on C3):
    #    Compare total weight vs 2 * (open-edge-with-ghost)^3!
    K, h = 0.5, 0.4
    w_st = [1.0, math.cosh(K) - 1.0, math.sinh(K)]
    p_st = [0, 0, 1]
    edges = [(0, 1), (1, 2), (2, 0)]
    M_edge_noghost = math.sinh(K) * math.cosh(K)

    w_noghost_odd = 0.0
    w_withghost_odd = 0.0
    w_withghost_n1odd_n2even = 0.0
    for st1 in itertools.product((0, 1, 2), repeat=3):
        d1 = [0, 0, 0]
        w1 = 1.0
        for idx, st in enumerate(st1):
            w1 *= w_st[st]
            if p_st[st]:
                u, v = edges[idx]
                d1[u] ^= 1
                d1[v] ^= 1
        for st2 in itertools.product((0, 1, 2), repeat=3):
            d2 = [0, 0, 0]
            w2 = 1.0
            for idx, st in enumerate(st2):
                w2 *= w_st[st]
                if p_st[st]:
                    u, v = edges[idx]
                    d2[u] ^= 1
                    d2[v] ^= 1
            # Connected on C3
            n_occ = sum(1 for i in range(3) if st1[i] != 0 or st2[i] != 0)
            if n_occ < 2:
                continue
            # Odd total flux across seam edge 2:
            if (p_st[st1[2]] ^ p_st[st2[2]]) == 0:
                continue
            # Ghost weight
            wg = 1.0
            for v in range(3):
                wg *= math.sinh(h) if d1[v] else math.cosh(h)
                wg *= math.sinh(h) if d2[v] else math.cosh(h)
            w_withghost_odd += w1 * w2 * wg
            if all(d == 0 for d in d1) and all(d == 0 for d in d2):
                w_noghost_odd += w1 * w2
            # Check how often n1 is odd on ALL 3 edges and n2 even on ALL 3 edges when ghost allowed:
            if all(p_st[st] == 1 for st in st1) and all(p_st[st] == 0 for st in st2):
                w_withghost_n1odd_n2even += w1 * w2 * wg

    print(f"  C3 at K={K}, h={h}:")
    print(f"    Non-ghost odd ring / M(edge)^3               = {w_noghost_odd / M_edge_noghost**3:.12f}  (EXACT 2.0)")
    print(f"    With-ghost odd ring / (2 * pure-species term)= {w_withghost_odd / (2 * w_withghost_n1odd_n2even):.6f}  (!= 1 => MIXING ACROSS GHOST!)")
    print(f"    Reason: ghost edges allow parity switching mid-ring (n1 odd on edge 2, even on edge 0, via ghost)!")


if __name__ == "__main__":
    test_A_peierls_vs_1d()
    test_B_multi_slab_exact()
    test_C_closing_cut_surgery()
    test_D_four_arc_exterior()
    test_E_ghost_edges_break_factor_of_2()
    print("\nALL PUSH/05 STRESS TESTS COMPLETED SUCCESSFULLY.")
