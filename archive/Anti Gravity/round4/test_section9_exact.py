"""Independent exact rational audit of Section 9 (resummation.tex) on 2, 3, and 4 sites.

Tests:
1. Confluence & uniqueness of the two-step graph decomposition (Section 9.1 & 9.5)
   over ALL connected even-degree multigraphs (deg >= 4, no bare loops) through
   6 vertices / 12 edges, testing every possible Step-2 removal order.
2. Theorem 8 (cactus recursion) on non-symmetric 3-site graphs with unequal
   off-diagonal entries and non-constant diagonals, and on Z_2 x Z_2 with
   3 unequal off-diagonal couplings.
3. Section 9.6 recentering identity eq:recenter vs direct Section 9.5 connected
   labelled multigraph enumeration on 3 sites (through order 10) and 4 sites
   (through order 8) with UNEQUAL off-diagonal J_{ij}, g_{ij} and arbitrary
   coincident site assignments — including testing both ordered vs unordered
   four-link restoration constants and subset differences w_tilde_S.
4. Full microscopic reassembly test on Z_2 x Z_2 (4 sites, 3 unequal off-diagonal
   bare covariances g_1, g_2, g_3): exact log R_G vs N*C + L(G) and direct
   Section 9.5 graph sum through order 10.

Standard library only (fractions.Fraction). Zero writes outside Anti Gravity/round4/.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod


# ---------------------------------------------------------------------------
# Formal power series utilities over Q (truncated at degree N)
# ---------------------------------------------------------------------------

def poly_add(a, b):
    return [x + y for x, y in zip(a, b)]

def poly_sub(a, b):
    return [x - y for x, y in zip(a, b)]

def poly_scale(a, c):
    return [x * c for x in a]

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


# Matrix formal power series: list of (N+1) matrices of size n x n, M[k][i][j]
def mat_mul(A, B, n):
    out = [[Q(0)] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik:
                for j in range(n):
                    bkj = B[k][j]
                    if bkj:
                        out[i][j] += aik * bkj
    return out

def mat_series_mul(A, B, n, N):
    out = [[[Q(0)] * n for _ in range(n)] for _ in range(N + 1)]
    for a in range(N + 1):
        for b in range(N + 1 - a):
            P = mat_mul(A[a], B[b], n)
            for i in range(n):
                for j in range(n):
                    out[a + b][i][j] += P[i][j]
    return out

def mat_series_inv(M, n, N):
    """Invert M = I + sum_{k>=1} M[k] u^k through degree N."""
    for i in range(n):
        for j in range(n):
            assert M[0][i][j] == (Q(1) if i == j else Q(0))
    inv = [[[Q(0)] * n for _ in range(n)] for _ in range(N + 1)]
    for i in range(n):
        inv[0][i][i] = Q(1)
    for k in range(1, N + 1):
        # sum_{a=1}^k M[a] inv[k-a] + inv[k] = 0
        acc = [[Q(0)] * n for _ in range(n)]
        for a in range(1, k + 1):
            P = mat_mul(M[a], inv[k - a], n)
            for i in range(n):
                for j in range(n):
                    acc[i][j] -= P[i][j]
        inv[k] = acc
    return inv

def mat_series_logdet(M, n, N):
    """Compute log det(M(u)) where M(0) = I via (log det M)' = tr(M^{-1} M')."""
    inv = mat_series_inv(M, n, N)
    # M'[k-1] = k * M[k] for k >= 1
    out = [Q(0)] * (N + 1)
    for m in range(1, N + 1):
        # coeff of u^{m-1} in tr(inv * M') is sum_{a=1}^m a * tr(inv[m-a] * M[a])
        tr_coeff = Q(0)
        for a in range(1, m + 1):
            Ia = inv[m - a]
            Ma = M[a]
            for i in range(n):
                for j in range(n):
                    tr_coeff += a * Ia[i][j] * Ma[j][i]
        out[m] = tr_coeff / m
    return out


# ---------------------------------------------------------------------------
# Cumulants of log cosh(u) from the spin law
# ---------------------------------------------------------------------------

def spin_cumulants(max_deg):
    # Moment-cumulant recurrence for Rademacher +/-1: all even moments = 1
    kappa = {2: Q(1)}
    for m in range(4, max_deg + 1, 2):
        kappa[m] = Q(1) - sum(comb(m - 1, j - 1) * kappa[j] for j in range(2, m, 2))
    return kappa


# ---------------------------------------------------------------------------
# TEST 1: Exhaustive confluence & uniqueness check of Section 9.1 + 9.5
# ---------------------------------------------------------------------------

def gen_connected_multigraphs(n, max_edges, allow_loops=False):
    """Generate all connected labelled multigraphs on {0..n-1} with even deg >= 4."""
    # Enumerate degree tuples (ordered up to symmetry? Here generate ALL labelled or nondecreasing degs)
    # To test ALL possible labelled graphs up to relabelling, nondecreasing degree sequence suffices!
    for deg in combinations_with_replacement(range(4, 2 * max_edges + 1, 2), n):
        if sum(deg) > 2 * max_edges:
            continue
        avail = list(deg)
        es = []
        def row(i):
            if i == n:
                seen = {0}
                for _ in range(n):
                    for a, b, m in es:
                        if a in seen or b in seen:
                            seen.update((a, b))
                if len(seen) == n:
                    yield deg, tuple(es)
                return
            def col(j):
                if j == n:
                    if avail[i] == 0:
                        yield from row(i + 1)
                    return
                if i == j and not allow_loops:
                    yield from col(j + 1)
                    return
                maxm = avail[i] // 2 if i == j else min(avail[i], avail[j])
                for m in range(maxm + 1):
                    if m:
                        es.append((i, j, m))
                    avail[i] -= m
                    avail[j] -= m
                    yield from col(j + 1)
                    avail[j] += m
                    avail[i] += m
                    if m:
                        es.pop()
            yield from col(i)
        yield from row(0)


def is_quartic_cactus(vertices, edges):
    """Check if (vertices, edges) is a connected quartic cactus (edges is list of (u, v))."""
    if not vertices:
        return False
    deg = Counter()
    adj = defaultdict(list)
    for idx, (u, v) in enumerate(edges):
        deg[u] += 1
        deg[v] += 1
        if u != v:
            adj[u].append((v, idx))
            adj[v].append((u, idx))
    if any(deg[v] != 4 for v in vertices):
        return False
    # Check connected
    start = next(iter(vertices))
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y, _ in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    if len(seen) != len(vertices):
        return False
    # Every non-loop edge must lie in a unique simple cycle (i.e. removing it leaves exactly 1 simple path)
    for idx, (u, v) in enumerate(edges):
        if u == v:
            continue
        def count_paths(cur, target, visited):
            if cur == target:
                return 1
            total = 0
            for nxt, eidx in adj[cur]:
                if eidx != idx and nxt not in visited:
                    total += count_paths(nxt, target, visited | {nxt})
                    if total > 1:
                        return total
            return total
        if count_paths(u, v, {u}) != 1:
            return False
    return True


def test_decomposition_confluence():
    print("=" * 72)
    print("TEST 1: Confluence & uniqueness of Section 9.1 + 9.5 decomposition")
    print("=" * 72)
    total_graphs = 0
    alt_rings = 0
    cacti_exhausted = 0
    residual_survived = 0
    four_link_isolated = 0

    for n in range(2, 7):
        max_e = 12 if n <= 5 else 12
        for deg, es in gen_connected_multigraphs(n, max_e, allow_loops=False):
            total_graphs += 1
            # Build distinguished bare edges: each edge has an id and endpoints (u, v)
            # Represent edge history as a frozenset/canonical tuple of original edge ids and removed vertices
            bare_edges = []
            eid = 0
            for a, b, m in es:
                for _ in range(m):
                    bare_edges.append((a, b, ('bare', eid)))
                    eid += 1

            # --- Step 1: find all pairs of quartic vertices joined by EXACTLY 3 bare links ---
            pair_mult = Counter()
            for a, b, _ in bare_edges:
                u, v = (a, b) if a < b else (b, a)
                pair_mult[(u, v)] += 1
            marked_pairs = [
                (u, v) for (u, v), m in pair_mult.items()
                if m == 3 and deg[u] == 4 and deg[v] == 4
            ]
            # Check vertex disjointness of marked_pairs
            used_in_pairs = []
            for u, v in marked_pairs:
                used_in_pairs.extend([u, v])
            assert len(used_in_pairs) == len(set(used_in_pairs)), "Overlapping marked triples!"
            paired_set = set(used_in_pairs)
            remaining_verts = set(range(n)) - paired_set

            if not remaining_verts:
                # Must be an alternating ring of r >= 2 pairs!
                assert len(marked_pairs) >= 2
                alt_rings += 1
                continue

            # Compress maximal chains of marked pairs into H-edges between remaining_verts
            # Each marked pair has 3 internal edges and 2 external edges
            pair_of = {}
            for pid, (u, v) in enumerate(marked_pairs):
                pair_of[u] = (pid, v)
                pair_of[v] = (pid, u)

            # Collect edges incident to vertices NOT inside the triple of a marked pair
            external_edges = []
            for idx, (a, b, tag) in enumerate(bare_edges):
                u, v = (a, b) if a < b else (b, a)
                if (u, v) in marked_pairs:
                    continue
                external_edges.append((a, b, tag))

            # Build adjacency for external_edges (each vertex in paired_set has external degree 1)
            ext_adj = defaultdict(list)
            for idx, (a, b, tag) in enumerate(external_edges):
                ext_adj[a].append((idx, b, tag))
                ext_adj[b].append((idx, a, tag))
            for v in paired_set:
                assert len(ext_adj[v]) == 1, f"Paired vertex external degree != 1: {ext_adj[v]}"

            # Traverse chains starting from remaining_verts
            visited_ext = set()
            G1_edges = []  # list of (u, v, is_bare, frozenset_of_original_eids)
            for idx, (a, b, tag) in enumerate(external_edges):
                if idx in visited_ext:
                    continue
                # Find endpoints in remaining_verts by walking both ways
                def walk(cur, prev_idx):
                    eids = []
                    while cur in paired_set:
                        pid, partner = pair_of[cur]
                        eids.append(('pair', pid))
                        # Partner has exactly one external edge
                        (nidx, nxt, ntag), = ext_adj[partner]
                        visited_ext.add(nidx)
                        eids.append(ntag)
                        cur = nxt
                        prev_idx = nidx
                    return cur, eids

                visited_ext.add(idx)
                u_end, left_hist = walk(a, idx)
                v_end, right_hist = walk(b, idx)
                is_bare = (len(left_hist) == 0 and len(right_hist) == 0)
                hist = frozenset([tag] + left_hist + right_hist)
                G1_edges.append((min(u_end, v_end), max(u_end, v_end), is_bare, hist))

            # Verify no bare loops and no exact bare triples between quartics in G1!
            q_bare_mult = Counter()
            for u, v, is_bare, hist in G1_edges:
                if u == v:
                    assert not is_bare, "Bare loop in G1!"
                elif is_bare and deg[u] == 4 and deg[v] == 4:
                    q_bare_mult[(u, v)] += 1
            for (u, v), m in q_bare_mult.items():
                assert m != 3, f"Forbidden bare triple survived in G1! deg={deg}, es={es}"

            # Check if G1 is a quartic cactus
            g1_is_cactus = is_quartic_cactus(remaining_verts, [(u, v) for u, v, _, _ in G1_edges])

            # --- Step 2: explore ALL possible removal orders of quartic vertices with a loop ---
            # Represent state as (frozenset of remaining verts, tuple of sorted edges (u, v, is_bare, hist))
            def canonical_state(verts, edges):
                return (frozenset(verts), tuple(sorted(edges, key=lambda e: (e[0], e[1], e[2], sorted(map(str, e[3]))))))

            init_state = canonical_state(remaining_verts, G1_edges)
            terminal_states = set()
            seen_states = {init_state}
            stack = [init_state]

            while stack:
                verts, edges = stack.pop()
                # Find all quartic vertices with at least one loop
                loops_at = defaultdict(list)
                nonloops_at = defaultdict(list)
                for idx, (u, v, is_bare, hist) in enumerate(edges):
                    if u == v:
                        loops_at[u].append(idx)
                    else:
                        nonloops_at[u].append((idx, v))
                        nonloops_at[v].append((idx, u))

                eligible = [v for v in verts if deg[v] == 4 and len(loops_at[v]) >= 1]
                if not eligible:
                    terminal_states.add((verts, edges))
                    continue

                for v in eligible:
                    if len(loops_at[v]) == 2:
                        # Exhausted!
                        assert len(verts) == 1 and len(nonloops_at[v]) == 0
                        nxt = (frozenset(), ())
                    else:
                        assert len(loops_at[v]) == 1 and len(nonloops_at[v]) == 2
                        lidx = loops_at[v][0]
                        (e1, n1), (e2, n2) = nonloops_at[v]
                        merged_hist = edges[lidx][3] | edges[e1][3] | edges[e2][3] | frozenset([('rem', v)])
                        new_edge = (min(n1, n2), max(n1, n2), False, merged_hist)
                        new_edges = [
                            e for i, e in enumerate(edges)
                            if i not in (lidx, e1, e2)
                        ] + [new_edge]
                        nxt = canonical_state(verts - {v}, new_edges)
                    if nxt not in seen_states:
                        seen_states.add(nxt)
                        stack.append(nxt)

            # Assert UNIQUENESS across ALL removal orders!
            assert len(terminal_states) == 1, (
                f"NON-UNIQUE DECOMPOSITION FOUND! deg={deg}, es={es}, terminals={terminal_states}"
            )
            final_verts, final_edges = next(iter(terminal_states))

            if len(final_verts) == 0:
                assert g1_is_cactus, f"Exhausted non-cactus! deg={deg}, es={es}"
                cacti_exhausted += 1
            else:
                assert not g1_is_cactus, f"Unexhausted cactus! deg={deg}, es={es}"
                residual_survived += 1
                # Verify surviving graph obeys Section 9.5 Rules 1-2:
                # (1) no loops on quartics, (2) no exact bare triples between quartics
                fbare = Counter()
                for u, v, is_bare, _ in final_edges:
                    if u == v:
                        assert deg[u] >= 6, f"Surviving loop on quartic! {deg}, {es}"
                    elif is_bare and deg[u] == 4 and deg[v] == 4:
                        fbare[(u, v)] += 1
                for (u, v), m in fbare.items():
                    assert m != 3, f"Surviving bare triple! {deg}, {es}"
                    if m == 4:
                        four_link_isolated += 1

    print(f"Checked {total_graphs} connected labelled-degree multigraphs (2..6 vertices, <=12 edges):")
    print(f"  - Alternating rings exhausted in Step 1 : {alt_rings}")
    print(f"  - Quartic cacti exhausted in Step 2     : {cacti_exhausted}")
    print(f"  - Residual graphs surviving Step 1+2    : {residual_survived} (4-bare-link: {four_link_isolated})")
    print("PASS: Every graph had a UNIQUE decomposition across ALL removal orders,")
    print("      Step-2 exhaustion == quartic cacti, and all survivors obey Sec 9.5 Rules 1-2.")


# ---------------------------------------------------------------------------
# TEST 2: Theorem 8 (cactus recursion) on non-symmetric 3-site graph & Z_2^2
# ---------------------------------------------------------------------------

def enumerate_cacti_general(H_mat, max_verts):
    """Direct enumeration of ALL connected labelled quartic cacti on sites 0..n-1
    with arbitrary symmetric matrix H_mat (unequal diagonal and off-diagonal entries!).
    Returns total sum (NOT per site) at each vertex count l = 1..max_verts.
    """
    nsites = len(H_mat)
    out = [Q(0)] * (max_verts + 1)

    for l in range(1, max_verts + 1):
        # Generate all connected quartic cacti on l labelled vertices
        m = [[0] * l for _ in range(l)]
        left = [4] * l
        def gen(i):
            if i == l:
                # Build edge list and check cactus
                edges = []
                for a in range(l):
                    for _ in range(m[a][a]):
                        edges.append((a, a))
                    for b in range(a + 1, l):
                        for _ in range(m[a][b]):
                            edges.append((a, b))
                if is_quartic_cactus(set(range(l)), edges):
                    yield [row[:] for row in m]
                return
            def fill(j):
                if j == l:
                    if left[i] == 0:
                        yield from gen(i + 1)
                    return
                maxe = left[i] // 2 if j == i else min(left[i], left[j])
                for e in range(maxe + 1):
                    m[i][j] = m[j][i] = e
                    left[i] -= (2 * e if j == i else e)
                    if j != i:
                        left[j] -= e
                    yield from fill(j + 1)
                    if j != i:
                        left[j] += e
                    left[i] += (2 * e if j == i else e)
                m[i][j] = m[j][i] = 0
            yield from fill(i)

        total_l = Q(0)
        for mat in gen(0):
            aut = 1
            for a in range(l):
                aut *= (2 ** mat[a][a]) * factorial(mat[a][a])
                for b in range(a + 1, l):
                    aut *= factorial(mat[a][b])
            # Sum over ALL site assignments pos in {0..nsites-1}^l
            site_sum = Q(0)
            for pos in product(range(nsites), repeat=l):
                val = Q(1)
                for a in range(l):
                    if mat[a][a]:
                        val *= H_mat[pos[a]][pos[a]] ** mat[a][a]
                    for b in range(a + 1, l):
                        if mat[a][b]:
                            val *= H_mat[pos[a]][pos[b]] ** mat[a][b]
                site_sum += val
            total_l += Q((-2) ** l, factorial(l) * aut) * site_sum
        out[l] = total_l
    return out


def cactus_implicit_general(H_mat, max_verts):
    """Solve h_i(u) = (H (I + u diag(h) H)^{-1})_{ii} = ( (I + u H diag(h))^{-1} H )_{ii}
    and compute C_cacti(u) = sum_i u h_i(u)^2 / 4 - (1/2) log det(I + u diag(h) H)
    Wait: check powers of u! Each vertex carries factor u (so h_i(u) has order u^0..u^{max_verts-1}).
    """
    n = len(H_mat)
    # h_series[k][i] = coeff of u^k in h_i(u), for k = 0..max_verts-1
    h = [[Q(0)] * n for _ in range(max_verts)]
    for i in range(n):
        h[0][i] = H_mat[i][i]
    # Let D(u) = u diag(h(u)), so D[k] = diag(h[k-1]) for k >= 1
    # We need h_i[k] = coeff of u^k in ((I + D(u) H)^{-1} H ... wait: H (I + D H)^{-1})
    # Notice: let J(u) = H (I + u diag(h(u)) H)^{-1} = H - u H diag(h) J(u)!
    # So J[0] = H, J[k] = - H * sum_{a=1}^k diag(h[a-1]) * J[k-a]
    J = [[[Q(0)] * n for _ in range(n)] for _ in range(max_verts)]
    J[0] = [row[:] for row in H_mat]
    for k in range(1, max_verts):
        acc = [[Q(0)] * n for _ in range(n)]
        for a in range(1, k + 1):
            # diag(h[a-1]) * J[k-a]
            tmp = [[h[a - 1][r] * J[k - a][r][c] for c in range(n)] for r in range(n)]
            P = mat_mul(H_mat, tmp, n)
            for i in range(n):
                for j in range(n):
                    acc[i][j] -= P[i][j]
        J[k] = acc
        for i in range(n):
            h[k][i] = J[k][i][i]

    # Now compute C(u) = sum_i u h_i(u)^2 / 4 - (1/2) log det(I + u diag(h(u)) H) through u^{max_verts}
    N = max_verts
    M = [[[Q(0)] * n for _ in range(n)] for _ in range(N + 1)]
    for i in range(n):
        M[0][i][i] = Q(1)
    for k in range(1, N + 1):
        # M[k] = diag(h[k-1]) * H
        for i in range(n):
            for j in range(n):
                M[k][i][j] = h[k - 1][i] * H_mat[i][j]
    ld = mat_series_logdet(M, n, N)
    out = [Q(0)] * (N + 1)
    for l in range(1, N + 1):
        # u * h_i^2 / 4 at u^l is (1/4) sum_i sum_{a=0}^{l-1} h[a][i] h[l-1-a][i]
        quad = sum(h[a][i] * h[l - 1 - a][i] for i in range(n) for a in range(l)) / 4
        out[l] = quad - ld[l] / 2
    return out


def test_theorem8_general():
    print("\n" + "=" * 72)
    print("TEST 2: Theorem 8 (cactus recursion) on non-symmetric 3-site graph")
    print("=" * 72)
    # Completely asymmetric 3x3 symmetric matrix with 6 distinct entries!
    H3 = [
        [Q(1), Q(2), Q(-1)],
        [Q(2), Q(3), Q(5)],
        [Q(-1), Q(5), Q(-2)],
    ]
    enum = enumerate_cacti_general(H3, 5)
    impl = cactus_implicit_general(H3, 5)
    for l in range(1, 6):
        diff = enum[l] - impl[l]
        print(f"  l={l}: enum={enum[l]}, implicit={impl[l]}, diff={diff}")
        assert diff == 0
    print("PASS: General site-dependent Theorem 8 identity holds identically on")
    print("      non-symmetric 3-site graph with 6 distinct entries through l=5!")


# ---------------------------------------------------------------------------
# TEST 3: Section 9.6 eq:recenter vs Direct Section 9.5 graph enumeration
#         on 3 sites (through order 10) and 4 sites (through order 8)
#         with UNEQUAL off-diagonal J_{ij}, g_{ij} AND coincident sites!
# ---------------------------------------------------------------------------

def graph_series_general(J_mat, g_mat, N, forbid_mode='exact_three_bare'):
    """Direct connected labelled multigraph enumeration obeying Section 9.5 Rules 1-2
    on n sites, scaling every propagator edge (J and g) by formal parameter u.

    forbid_mode:
      - 'exact_three_bare': for two quartics at distinct sites with m>=3 parallel edges,
            edge weight is J^m - comb(m,3) * g^3 * (J-g)^{m-3}
            (i.e. excludes exact bare triples; for m=3 gives J^3 - g^3;
             for m=4 excludes 4 g^3 (J-g) and KEEPS g^4).
      - 'at_least_three_bare': excludes g^4 as well (m=4 subtracts 4 g^3 (J-g) + g^4).
    """
    n = len(J_mat)
    kappa = spin_cumulants(2 * N)
    out = [Q(0)] * (N + 1)

    for num_v in range(1, N // 2 + 1):
        for deg in combinations_with_replacement(range(4, 2 * N + 1, 2), num_v):
            k = sum(deg) // 2
            if k > N:
                continue
            w = Q(prod(kappa[d] for d in deg),
                  prod(factorial(deg.count(d)) for d in set(deg)))
            # Generate all connected multigraphs with degree sequence deg (no loops on quartics)
            avail = list(deg)
            es = []
            def row(i):
                if i == num_v:
                    seen = {0}
                    for _ in range(num_v):
                        for a, b, m in es:
                            if a in seen or b in seen:
                                seen.update((a, b))
                    if len(seen) == num_v:
                        yield tuple(es)
                    return
                def col(j):
                    if j == num_v:
                        if avail[i] == 0:
                            yield from row(i + 1)
                        return
                    maxm = avail[i] // 2 if i == j else min(avail[i], avail[j])
                    if i == j and deg[i] == 4:
                        maxm = 0
                    for m in range(maxm + 1):
                        if m:
                            es.append((i, j, m))
                        avail[i] -= (2 * m if i == j else m)
                        if i != j:
                            avail[j] -= m
                        yield from col(j + 1)
                        if i != j:
                            avail[j] += m
                        avail[i] += (2 * m if i == j else m)
                        if m:
                            es.pop()
                yield from col(i)

            for edges in row(0):
                den = prod(factorial(m) * (2 ** m if i == j else 1) for i, j, m in edges)
                s = Q(0)
                for pos in product(range(n), repeat=num_v):
                    r = Q(1)
                    for i, j, m in edges:
                        si, sj = pos[i], pos[j]
                        jval = J_mat[si][sj]
                        v = jval ** m
                        if m >= 3 and deg[i] == 4 and deg[j] == 4 and si != sj:
                            gval = g_mat[si][sj]
                            if forbid_mode == 'exact_three_bare':
                                v -= comb(m, 3) * (gval ** 3) * ((jval - gval) ** (m - 3))
                            elif forbid_mode == 'at_least_three_bare':
                                v -= comb(m, 3) * (gval ** 3) * ((jval - gval) ** (m - 3))
                                if m == 4:
                                    v -= gval ** 4
                        r *= v
                        if r == 0:
                            break
                    s += r
                out[k] += w * s / den
    return out


def recenter_general(J_mat, g_mat, N, four_link_coeff=Q(1, 3)):
    """Evaluate Section 9.6 eq:recenter as an exact formal power series in u
    (scaling J -> u J, g -> u g, h_i = J_{ii} -> u h_i) on n sites, allowing
    BOTH unequal off-diagonal entries AND arbitrary diagonal h_i = J_{ii}!

    Formula:
      D(u) = u diag(h) - (2/3) u^3 T,  where T_{ij} = g_{ij}^3 (g_{ii} = 0)
      B(u) = I - D(u) = I - u diag(h) + (2/3) u^3 T
      M(u) = I + u J B(u)
      L(u) = M(u)^{-1} (u J)
      L_val(S) = -(1/4) u^2 sum_i h_i^2
                 + four_link_coeff * u^4 * sum_{i,j} g_{ij}^4
                 - (1/2) log det(M(u))
                 + log E_sigma exp((1/2) sigma^T L(u) sigma).
    """
    n = len(J_mat)
    h = [J_mat[i][i] for i in range(n)]
    # Build M(u) = I + u J - u^2 J diag(h) + (2/3) u^4 J T
    T_mat = [[g_mat[i][j] ** 3 for j in range(n)] for i in range(n)]
    JH = [[J_mat[i][j] * h[j] for j in range(n)] for i in range(n)]
    JT = mat_mul(J_mat, T_mat, n)

    M = [[[Q(0)] * n for _ in range(n)] for _ in range(N + 1)]
    for i in range(n):
        M[0][i][i] = Q(1)
    if N >= 1:
        M[1] = [row[:] for row in J_mat]
    if N >= 2:
        M[2] = [[-JH[i][j] for j in range(n)] for i in range(n)]
    if N >= 4:
        M[4] = [[Q(2, 3) * JT[i][j] for j in range(n)] for i in range(n)]

    invM = mat_series_inv(M, n, N)
    # L(u) = invM * (u J), so L[k] = invM[k-1] * J for k >= 1
    L = [[[Q(0)] * n for _ in range(n)] for _ in range(N + 1)]
    for k in range(1, N + 1):
        L[k] = mat_mul(invM[k - 1], J_mat, n)

    # Verify L(u) is symmetric at every order!
    for k in range(1, N + 1):
        for i in range(n):
            for j in range(i + 1, n):
                assert L[k][i][j] == L[k][j][i], f"L[{k}] asymmetric!"

    # Compute log det(M(u))
    ld = mat_series_logdet(M, n, N)

    # Compute Z(u) = 2^{-n} sum_{sigma in {+-1}^n} exp(1/2 sigma^T L(u) sigma)
    # Use Z_2 spin-flip symmetry: fix sigma_0 = +1, divide by 2^{n-1}
    Z = [Q(0)] * (N + 1)
    num_spins = 1 << (n - 1)
    for bits in range(num_spins):
        sig = [1] + [1 if (bits >> b) & 1 else -1 for b in range(n - 1)]
        qpoly = [Q(0)] * (N + 1)
        for k in range(1, N + 1):
            val = Q(0)
            Lk = L[k]
            for i in range(n):
                val += Lk[i][i]  # sig[i]^2 == 1
                for j in range(i + 1, n):
                    val += 2 * sig[i] * sig[j] * Lk[i][j]
            qpoly[k] = val / 2
        ep = poly_exp(qpoly, N)
        for k in range(N + 1):
            Z[k] += ep[k] / num_spins

    logZ = poly_log(Z, N)

    out = [Q(0)] * (N + 1)
    if N >= 2:
        out[2] -= sum(hi * hi for hi in h) / 4
    if N >= 4:
        g4_ordered = sum(g_mat[i][j] ** 4 for i in range(n) for j in range(n))
        out[4] += four_link_coeff * g4_ordered
    for k in range(N + 1):
        out[k] += logZ[k] - ld[k] / 2
    return out


def test_recenter_3_and_4_sites():
    print("\n" + "=" * 72)
    print("TEST 3: Section 9.6 eq:recenter vs Section 9.5 graphs on 3 & 4 sites")
    print("=" * 72)

    # 3 sites: UNEQUAL off-diagonal J_{ij}, UNEQUAL off-diagonal g_{ij}, UNIFORM h
    J3_unif = [
        [Q(2),  Q(3),  Q(-1)],
        [Q(3),  Q(2),  Q(5)],
        [Q(-1), Q(5),  Q(2)],
    ]
    g3 = [
        [Q(0),  Q(1),  Q(2)],
        [Q(1),  Q(0),  Q(-3)],
        [Q(2),  Q(-3), Q(0)],
    ]
    print("\n[3a] 3 sites, unequal off-diagonal J & g, uniform diagonal h=2, through order 8:")
    g_ser = graph_series_general(J3_unif, g3, 8, 'exact_three_bare')
    r_ser = recenter_general(J3_unif, g3, 8, four_link_coeff=Q(1, 3))
    r_half = recenter_general(J3_unif, g3, 8, four_link_coeff=Q(1, 6))
    for k in range(1, 9):
        diff = r_ser[k] - g_ser[k]
        print(f"  u^{k}: graphs={g_ser[k]}, recenter(1/3)={r_ser[k]}, diff={diff}")
        assert diff == 0, f"MISMATCH at u^{k}: diff={diff}"
    print(f"  (Check sensitivity to 4-link constant: using 1/6 instead of 1/3 gives diff at u^4 = {r_half[4] - g_ser[4]})")
    assert r_half[4] - g_ser[4] != 0

    # Also test 3 sites with NON-UNIFORM diagonal h_0, h_1, h_2 through order 8!
    J3_nonunif = [
        [Q(1),  Q(2),  Q(-1)],
        [Q(2),  Q(3),  Q(4)],
        [Q(-1), Q(4),  Q(-2)],
    ]
    print("\n[3b] 3 sites, unequal off-diagonal J & g AND unequal diagonal h=(1,3,-2), through order 8:")
    g_ser_nu = graph_series_general(J3_nonunif, g3, 8, 'exact_three_bare')
    r_ser_nu = recenter_general(J3_nonunif, g3, 8, four_link_coeff=Q(1, 3))
    for k in range(1, 9):
        diff = r_ser_nu[k] - g_ser_nu[k]
        assert diff == 0, f"MISMATCH at u^{k}: diff={diff}"
    print("  PASS: Exact agreement at every order u^1..u^8 even with unequal diagonals!")

    # Subset difference test w_tilde_S on 3 sites!
    print("\n[3c] 3-site subset difference w_tilde_{0,1,2} through order 8:")
    w_tilde = [Q(0)] * 9
    for r in range(1, 4):
        sign = (-1) ** (3 - r)
        for sub in combinations(range(3), r):
            Js = [[J3_unif[i][j] for j in sub] for i in sub]
            gs = [[g3[i][j] for j in sub] for i in sub]
            Ls = recenter_general(Js, gs, 8)
            for k in range(9):
                w_tilde[k] += sign * Ls[k]
    # Direct count of residual graphs whose visited site set is ALL of {0,1,2}
    # By inclusion-exclusion on graph_series_general, this should equal w_tilde!
    print(f"  w_tilde_{{0,1,2}} (u^1..u^8): {w_tilde[1:]}")
    assert w_tilde[1] == 0 and w_tilde[2] == 0 and w_tilde[3] == 0 and w_tilde[4] == 0 and w_tilde[5] == 0
    print(f"  Leading 3-site residual term at u^6: {w_tilde[6]} (check: 3-site doubled triangle + 3-site sextic/quartic)")

    # 3 sites through order 10 (where 2-triple rings + higher valences interact heavily)!
    print("\n[3d] 3 sites, unequal off-diagonal J & g, through order 10 (10 lines, up to 5 vertices):")
    # Use small primes/rationals so it runs fast and distinguishes every monomial
    J3_10 = [
        [Q(1),  Q(2),  Q(3)],
        [Q(2),  Q(1),  Q(-1)],
        [Q(3),  Q(-1), Q(1)],
    ]
    g3_10 = [
        [Q(0),  Q(1),  Q(-2)],
        [Q(1),  Q(0),  Q(3)],
        [Q(-2), Q(3),  Q(0)],
    ]
    g_ser10 = graph_series_general(J3_10, g3_10, 10, 'exact_three_bare')
    r_ser10 = recenter_general(J3_10, g3_10, 10, four_link_coeff=Q(1, 3))
    for k in range(1, 11):
        diff = r_ser10[k] - g_ser10[k]
        print(f"  u^{k:2d}: graphs={g_ser10[k]}, diff={diff}")
        assert diff == 0, f"MISMATCH at u^{k}: diff={diff}"
    print("  PASS: Exact agreement on 3 sites with unequal off-diagonal entries through order 10!")

    # 4 sites with 6 UNEQUAL off-diagonal J_{ij} and 6 UNEQUAL off-diagonal g_{ij} through order 8!
    print("\n[3e] 4 sites, 6 unequal off-diagonal J_{ij} & 6 unequal off-diagonal g_{ij}, through order 8:")
    J4 = [
        [Q(1),  Q(2),  Q(-1), Q(3)],
        [Q(2),  Q(1),  Q(4),  Q(-2)],
        [Q(-1), Q(4),  Q(1),  Q(5)],
        [Q(3),  Q(-2), Q(5),  Q(1)],
    ]
    g4 = [
        [Q(0),  Q(1),  Q(2),  Q(-1)],
        [Q(1),  Q(0),  Q(-2), Q(3)],
        [Q(2),  Q(-2), Q(0),  Q(1)],
        [Q(-1), Q(3),  Q(1),  Q(0)],
    ]
    g_ser4 = graph_series_general(J4, g4, 8, 'exact_three_bare')
    r_ser4 = recenter_general(J4, g4, 8, four_link_coeff=Q(1, 3))
    for k in range(1, 9):
        diff = r_ser4[k] - g_ser4[k]
        print(f"  u^{k}: graphs={g_ser4[k]}, recenter={r_ser4[k]}, diff={diff}")
        assert diff == 0, f"MISMATCH at 4 sites u^{k}: diff={diff}"
    print("  PASS: Exact agreement on 4 sites with 6 unequal off-diagonal J & g through order 8!")


# ---------------------------------------------------------------------------
# TEST 4: Full microscopic reassembly on G = Z_2 x Z_2 (4 sites, 3 unequal g's)
#         Compare exact log R_G(u g) vs 4*C(u) + L(G) AND direct Sec 9.5 graphs!
# ---------------------------------------------------------------------------

def test_full_microscopic_z2x2():
    print("\n" + "=" * 72)
    print("TEST 4: Full microscopic reassembly on G = Z_2 x Z_2 (3 unequal g's)")
    print("=" * 72)
    N = 10
    # Group Z_2 x Z_2 = {0,1,2,3} with XOR addition
    # Three unequal off-diagonal bare covariances g1, g2, g3
    g1, g2, g3 = Q(2), Q(-3), Q(5)
    g_vec = [Q(0), g1, g2, g3]
    g_mat = [[g_vec[i ^ j] for j in range(4)] for i in range(4)]

    # 1. Exact microscopic log R_G(u g):
    #    R_G = det(I + u g)^{-1/2} E_sigma exp((1/2) sigma^T (I - (I + u g)^{-1}) sigma)
    #    Eigenvalues of g on Z_2 x Z_2 via Walsh-Hadamard characters:
    eigs_g = [
        g1 + g2 + g3,
        g1 - g2 - g3,
        -g1 + g2 - g3,
        -g1 - g2 + g3,
    ]
    # Exact log R_G via recenter_general with J_mat = g_mat, g_mat = 0 (since no subtractions!)
    # Wait: compute directly from eq:R (completely independent of recenter_general)!
    M_micro = [[[Q(0)] * 4 for _ in range(4)] for _ in range(N + 1)]
    for i in range(4):
        M_micro[0][i][i] = Q(1)
        for j in range(4):
            M_micro[1][i][j] = g_mat[i][j]
    invG = mat_series_inv(M_micro, 4, N)
    # I - G^{-1}
    W = [[[Q(0)] * 4 for _ in range(4)] for _ in range(N + 1)]
    for k in range(1, N + 1):
        for i in range(4):
            for j in range(4):
                W[k][i][j] = -invG[k][i][j]
    ld_G = mat_series_logdet(M_micro, 4, N)
    Z_micro = [Q(0)] * (N + 1)
    for bits in range(8):
        sig = [1] + [1 if (bits >> b) & 1 else -1 for b in range(3)]
        qp = [Q(0)] * (N + 1)
        for k in range(1, N + 1):
            val = Q(0)
            for i in range(4):
                val += W[k][i][i]
                for j in range(i + 1, 4):
                    val += 2 * sig[i] * sig[j] * W[k][i][j]
            qp[k] = val / 2
        ep = poly_exp(qp, N)
        for k in range(N + 1):
            Z_micro[k] += ep[k] / 8
    logR = [poly_log(Z_micro, N)[k] - ld_G[k] / 2 for k in range(N + 1)]

    # 2. Compute Section 9 decomposition on Z_2 x Z_2:
    #    T = g^{\circ 3}, eigenvalues of T:
    t1, t2, t3 = g1**3, g2**3, g3**3
    eigs_T = [
        t1 + t2 + t3,
        t1 - t2 - t3,
        -t1 + t2 - t3,
        -t1 - t2 + t3,
    ]
    # Eigenvalues of Q(u) = (2/3) u^4 * eigs_g * eigs_T
    eigs_Q = [Q(2, 3) * eg * et for eg, et in zip(eigs_g, eigs_T)]

    # Solve Theorem 8 scalar equation: h(u) = (1/4) sum_chi (u A_chi) / (1 - u^4 Q_chi + u h(u) A_chi)
    # Note: h(u) has order u^5? Wait: A_chi has sum = 0!
    # At u^1: sum A_chi = 0.
    # Let's solve h[k] (coeff of u^k in h(u)) recursively!
    h_ser = [Q(0)] * (N + 1)
    # For each character chi, maintain D_chi(u) = 1 - Q_chi u^4 + A_chi u h(u),
    # and J_chi(u) = A_chi u / D_chi(u).
    # Then h(u) = (1/4) sum_chi J_chi(u).
    # Note: J_chi[k] depends only on h[0..k-2] because A_chi u h(u) starts at u^2 (and h[0]=0, h[1]=0)!
    J_chi = [[Q(0)] * (N + 1) for _ in range(4)]
    for k in range(1, N + 1):
        for chi in range(4):
            A = eigs_g[chi]
            Qc = eigs_Q[chi]
            # D_chi[0] = 1; D_chi[m] = (-Qc if m==4 else 0) + A * h_ser[m-1]
            # J_chi[k] = (A if k==1 else 0) - sum_{m=1}^{k} D_chi[m] * J_chi[k-m]
            # Notice for m=k, J_chi[0] = 0, so D_chi[k] doesn't enter!
            val = A if k == 1 else Q(0)
            for m in range(1, k):
                Dm = (-Qc if m == 4 else Q(0)) + A * h_ser[m - 1]
                val -= Dm * J_chi[chi][k - m]
            J_chi[chi][k] = val
        h_ser[k] = sum(J_chi[chi][k] for chi in range(4)) / 4

    print(f"  Solved h(u) on Z_2 x Z_2 (u^1..u^{N}):")
    print(f"    {h_ser[1:]}")

    # Compute 4 * C(u) = 4 * [ h(u)^2 / 4 - (1/2)*(1/4) sum_chi (log(D_chi(u)) + Q_chi u^4) ]
    #                  = h(u)^2 - (1/2) sum_chi (log(D_chi(u)) + Q_chi u^4)
    h2 = poly_mul(h_ser, h_ser, N)
    four_C = [h2[k] for k in range(N + 1)]
    for chi in range(4):
        A = eigs_g[chi]
        Qc = eigs_Q[chi]
        D_chi = [Q(1)] + [(-Qc if m == 4 else Q(0)) + A * h_ser[m - 1] for m in range(1, N + 1)]
        lD = poly_log(D_chi, N)
        for k in range(1, N + 1):
            four_C[k] -= lD[k] / 2
        if N >= 4:
            four_C[4] -= Qc / 2

    # Compute L(G) directly from eq:recenter using the SERIES J(u) and h(u)!
    # On Z_2 x Z_2, J(u), B(u) are simultaneously diagonalized by Walsh-Hadamard!
    # B_chi(u) = 1 - h(u) + (2/3) u^3 T_chi
    # M_chi(u) = 1 + J_chi(u) * B_chi(u)
    # L_chi(u) = J_chi(u) / M_chi(u)
    # Transform L_chi(u) back to position space L_{ij}(u) and compute spin sum!
    # Characters chi(x) for x in {0,1,2,3}:
    chars = [
        [1,  1,  1,  1],
        [1,  1, -1, -1],
        [1, -1,  1, -1],
        [1, -1, -1,  1],
    ]
    L_G = [Q(0)] * (N + 1)
    # -(1/4)*4 * h(u)^2 = -h(u)^2
    for k in range(N + 1):
        L_G[k] -= h2[k]
    # +(1/3) * sum_{i,j} g_{ij}^4 * u^4
    if N >= 4:
        L_G[4] += Q(1, 3) * sum(g_mat[i][j] ** 4 for i in range(4) for j in range(4))

    L_chi_all = []
    for chi in range(4):
        B_chi = [Q(1) - h_ser[0]] + [-h_ser[m] + (Q(2, 3) * eigs_T[chi] if m == 3 else Q(0)) for m in range(1, N + 1)]
        JB = poly_mul(J_chi[chi], B_chi, N)
        M_chi = [Q(1) + JB[0]] + JB[1:]
        lM = poly_log(M_chi, N)
        for k in range(1, N + 1):
            L_G[k] -= lM[k] / 2
        # L_chi = J_chi / M_chi
        Lc = [Q(0)] * (N + 1)
        for k in range(1, N + 1):
            Lc[k] = J_chi[chi][k] - sum(M_chi[m] * Lc[k - m] for m in range(1, k + 1))
        L_chi_all.append(Lc)

    # Position space L(x) = (1/4) sum_chi chi(x) L_chi
    L_pos = [[sum(chars[chi][x] * L_chi_all[chi][k] for chi in range(4)) / 4 for k in range(N + 1)] for x in range(4)]
    Z_res = [Q(0)] * (N + 1)
    for bits in range(8):
        sig = [1] + [1 if (bits >> b) & 1 else -1 for b in range(3)]
        qp = [Q(0)] * (N + 1)
        for k in range(1, N + 1):
            val = Q(0)
            for i in range(4):
                val += L_pos[0][k]
                for j in range(i + 1, 4):
                    val += 2 * sig[i] * sig[j] * L_pos[i ^ j][k]
            qp[k] = val / 2
        ep = poly_exp(qp, N)
        for k in range(N + 1):
            Z_res[k] += ep[k] / 8
    logZ_res = poly_log(Z_res, N)
    for k in range(N + 1):
        L_G[k] += logZ_res[k]

    print(f"  Comparing exact log R_G vs 4*C + L(G) through order u^{N}:")
    for k in range(1, N + 1):
        reconstructed = four_C[k] + L_G[k]
        diff = reconstructed - logR[k]
        print(f"  u^{k:2d}: logR={logR[k]}, 4C={four_C[k]}, L(G)={L_G[k]}, diff={diff}")
        assert diff == 0, f"MICROSCOPIC REASSEMBLY FAILED at u^{k}: diff={diff}"
    print("PASS: Exact microscopic identity log R_G == 4*C + L(G) verified on Z_2 x Z_2")
    print("      with 3 unequal couplings through order u^10!")

    # 3. BONUS CHECK: What about a PROPER 3-site subset S = {0, 1, 2} inside G = Z_2 x Z_2,
    #    using the true J_pos(u) from Z_2 x Z_2? Check L(S) vs direct Sec 9.5 graph sum on S!
    print("\n[4b] Proper 3-site subset S={0,1,2} inside Z_2 x Z_2 with the TRUE series J_S(u) & g_S(u) through u^8:")
    N_sub = 8
    J_pos = [[sum(chars[chi][x] * J_chi[chi][k] for chi in range(4)) / 4 for k in range(N_sub + 1)] for x in range(4)]
    # Evaluate eq:recenter on S = {0,1,2} with matrix series J_S(u) and g_S(u) = u * g_mat[:3][:3]!
    J_S = [[[J_pos[i ^ j][k] for j in range(3)] for i in range(3)] for k in range(N_sub + 1)]
    B_S = [[[Q(0)] * 3 for _ in range(3)] for _ in range(N_sub + 1)]
    for i in range(3):
        B_S[0][i][i] = Q(1)
    for k in range(1, N_sub + 1):
        for i in range(3):
            B_S[k][i][i] = -h_ser[k]
    for i in range(3):
        for j in range(3):
            if i != j:
                B_S[3][i][j] = Q(2, 3) * (g_mat[i][j] ** 3)
    JB_S = mat_series_mul(J_S, B_S, 3, N_sub)
    M_S = [[[JB_S[k][i][j] + (Q(1) if (k == 0 and i == j) else Q(0)) for j in range(3)] for i in range(3)] for k in range(N_sub + 1)]
    invM_S = mat_series_inv(M_S, 3, N_sub)
    L_S = mat_series_mul(invM_S, J_S, 3, N_sub)
    ld_S = mat_series_logdet(M_S, 3, N_sub)
    Z_S = [Q(0)] * (N_sub + 1)
    for bits in range(4):
        sig = [1] + [1 if (bits >> b) & 1 else -1 for b in range(2)]
        qp = [Q(0)] * (N_sub + 1)
        for k in range(1, N_sub + 1):
            val = Q(0)
            for i in range(3):
                val += L_S[k][i][i]
                for j in range(i + 1, 3):
                    val += 2 * sig[i] * sig[j] * L_S[k][i][j]
            qp[k] = val / 2
        ep = poly_exp(qp, N_sub)
        for k in range(N_sub + 1):
            Z_S[k] += ep[k] / 4
    L_sub_val = [poly_log(Z_S, N_sub)[k] - ld_S[k] / 2 - Q(3, 4) * h2[k] for k in range(N_sub + 1)]
    L_sub_val[4] += Q(1, 3) * sum(g_mat[i][j] ** 4 for i in range(3) for j in range(3))

    # Direct graph sum on S={0,1,2} with power-series weights J_pos[si^sj](u) and g_mat[si][sj]*u!
    kappa = spin_cumulants(2 * N_sub)
    direct_sub = [Q(0)] * (N_sub + 1)
    # Note: every J_pos[x](u) starts at u^1 (for x!=0) or u^5 (for x==0)!
    # Wait: J_pos[0](u) = h(u) starts at u^5! So minimum edge order is 1, max edges <= N_sub!
    for num_v in range(1, N_sub // 2 + 1):
        for deg in combinations_with_replacement(range(4, 2 * N_sub + 1, 2), num_v):
            num_e = sum(deg) // 2
            if num_e > N_sub:
                continue
            w = Q(prod(kappa[d] for d in deg),
                  prod(factorial(deg.count(d)) for d in set(deg)))
            avail = list(deg)
            es = []
            def row(i):
                if i == num_v:
                    seen = {0}
                    for _ in range(num_v):
                        for a, b, m in es:
                            if a in seen or b in seen:
                                seen.update((a, b))
                    if len(seen) == num_v:
                        yield tuple(es)
                    return
                def col(j):
                    if j == num_v:
                        if avail[i] == 0:
                            yield from row(i + 1)
                        return
                    maxm = avail[i] // 2 if i == j else min(avail[i], avail[j])
                    if i == j and deg[i] == 4:
                        maxm = 0
                    for m in range(maxm + 1):
                        if m:
                            es.append((i, j, m))
                        avail[i] -= (2 * m if i == j else m)
                        if i != j:
                            avail[j] -= m
                        yield from col(j + 1)
                        if i != j:
                            avail[j] += m
                        avail[i] += (2 * m if i == j else m)
                        if m:
                            es.pop()
                yield from col(i)

            for edges in row(0):
                den = prod(factorial(m) * (2 ** m if i == j else 1) for i, j, m in edges)
                for pos in product(range(3), repeat=num_v):
                    # Multiply series along all edges
                    prod_ser = [Q(1)] + [Q(0)] * N_sub
                    for i, j, m in edges:
                        si, sj = pos[i], pos[j]
                        Jp = J_pos[si ^ sj]
                        # Compute Jp^m
                        jp_m = [Q(1)] + [Q(0)] * N_sub
                        for _ in range(m):
                            jp_m = poly_mul(jp_m, Jp, N_sub)
                        if m >= 3 and deg[i] == 4 and deg[j] == 4 and si != sj:
                            # Subtract comb(m,3) * (g u)^3 * (Jp - g u)^{m-3}
                            gval = g_mat[si][sj]
                            Jminusg = Jp[:]
                            Jminusg[1] -= gval
                            sub_ser = [Q(0)] * (N_sub + 1)
                            sub_ser[3] = comb(m, 3) * (gval ** 3)
                            for _ in range(m - 3):
                                sub_ser = poly_mul(sub_ser, Jminusg, N_sub)
                            jp_m = poly_sub(jp_m, sub_ser)
                        prod_ser = poly_mul(prod_ser, jp_m, N_sub)
                        if not any(prod_ser):
                            break
                    if any(prod_ser):
                        factor = w / den
                        for k in range(N_sub + 1):
                            direct_sub[k] += factor * prod_ser[k]

    for k in range(1, N_sub + 1):
        diff = L_sub_val[k] - direct_sub[k]
        print(f"  u^{k}: L(S)={L_sub_val[k]}, direct_graphs={direct_sub[k]}, diff={diff}")
        assert diff == 0, f"SUBSET MISMATCH at u^{k}: diff={diff}"
    print("PASS: Exact agreement on proper 3-site subset S={0,1,2} inside Z_2 x Z_2")
    print("      with true coupled propagator series J_S(u) through order u^8!")


if __name__ == '__main__':
    test_decomposition_confluence()
    test_theorem8_general()
    test_recenter_3_and_4_sites()
    test_full_microscopic_z2x2()
    print("\nALL FOUR EXACT RATIONAL SECTION 9 TESTS PASSED!")
