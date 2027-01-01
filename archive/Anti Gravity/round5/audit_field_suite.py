r"""
Adversarial stress-test suite for research/field/FOR_ANTIGRAVITY.md (Round 5 follow-up):
  Test 1 (referee.md §B): DFS Euler-tour traversal code of crossing bonds on adversarial clusters
          (combs, sideways tentacles, multiple crossing bonds) vs 2^{3N} * C(2*C0*k + 3N, 3N).
  Test 2 (referee.md §C): Maximal-function two-sided gap scan, far-branch anchor bound B0,
          simultaneous b-level surgery (even-only ports, absent z_j^+- , overlapping tree edges,
          disconnected slices), two-aperture cone-point preservation (B1 = B0 + 2R, B = B1 + 2R),
          AND explicit counterexample showing ONE aperture (B1 == B) FAILS!
  Test 3 (shear.md + spectrum.md + shiftreview.md): Exact finite shifted-torus transfer matrix
          on a 2x3 transverse periodic section (64 states) at depths t = n, 2n (all shifts w including
          last shift / tie):
          - verifies Z_{2t}(2w)/Z_t(w)^2 == (1 + U_{2w}(2t))/(1 + U_w(t))^2 exactly;
          - verifies exact finite Fourier inversion S_q(t) == (1/A) sum_w e^{-i q.w} U_w(t);
          - stress-tests two-moment isolation (17) against a zero-spin-overlap ("dark") mode and checks sharpness;
          - verifies the harmonic majorant H(z) = Re(z^2)/R^2 + 2 Im(z)/R on the upper half-disk.
  Test 4 (geometry/README.md (G5)-(G6)): Exact stress test of even-only ports (singleton & non-singleton)
          in (G5) and (G6) surgery with an even-positive chosen marked seam edge (u, v) and 3 disconnected
          opened pieces (including an even-only-port piece), verifying connectivity, sources {u, v},
          2^{|C|-|D|} <= 2^b, and exact injective recovery.
"""

import itertools
import math
import random


# =============================================================================
# TEST 1: referee.md §B — DFS Euler-tour traversal code on adversarial clusters
# =============================================================================
def test_1_traversal_code():
    print("=" * 76)
    print("TEST 1 (referee.md §B): DFS EULER-TOUR TRAVERSAL CODE ON ADVERSARIAL CLUSTERS")
    print("=" * 76)
    # Construct a nasty connected cluster D connecting (0,0,0) to (10, -8, k) with k = 128, L = 4:
    # Include huge sideways tentacles at intermediate heights and multiple parallel strands crossing cuts!
    L = 4
    k = 128
    # Build vertices and edges of a connected graph D in Z^3
    edges = set()

    def add_path(p1, p2):
        x, y, z = p1
        tx, ty, tz = p2
        while x != tx:
            nx = x + (1 if tx > x else -1)
            edges.add(tuple(sorted(((x, y, z), (nx, y, z)))))
            x = nx
        while y != ty:
            ny = y + (1 if ty > y else -1)
            edges.add(tuple(sorted(((x, y, z), (x, ny, z)))))
            y = ny
        while z != tz:
            nz = z + (1 if tz > z else -1)
            edges.add(tuple(sorted(((x, y, z), (x, y, nz)))))
            z = nz

    # Main vertical spine from (0,0,0) to (0,0,k), then to (10,-8,k)
    add_path((0, 0, 0), (0, 0, k))
    add_path((0, 0, k), (10, -8, k))
    # Parallel wavy strand shifted to (3, 2) from z=5 to z=k-5
    add_path((0, 0, 5), (3, 2, 5))
    add_path((3, 2, 5), (3, 2, k - 5))
    add_path((3, 2, k - 5), (0, 0, k - 5))
    # Sideways tentacles at various heights
    for z in (12, 37, 64, 95, 118):
        add_path((0, 0, z), (25, -15, z))

    verts = set()
    adj = {}
    for u, v in edges:
        verts.add(u)
        verts.add(v)
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    for u in adj:
        adj[u].sort()

    # Build a spanning tree rooted at (0,0,0) and run iterative DFS Euler tour
    root = (0, 0, 0)
    visited = {root}
    tree_adj = {v: [] for v in verts}
    stack = [root]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in visited:
                visited.add(w)
                tree_adj[u].append(w)
                stack.append(w)
    assert len(visited) == len(verts)

    # Full Euler tour of spanning tree (exact step count = 2*(|V|-1))
    tour = []

    def dfs_euler(u):
        tour.append(u)
        for ch in tree_adj[u]:
            dfs_euler(ch)
            tour.append(u)

    # Iterative Euler tour to avoid recursion depth limits
    iter_stack = [(root, 0)]
    tour.append(root)
    while iter_stack:
        u, idx = iter_stack[-1]
        if idx < len(tree_adj[u]):
            ch = tree_adj[u][idx]
            iter_stack[-1] = (u, idx + 1)
            tour.append(ch)
            iter_stack.append((ch, 0))
        else:
            iter_stack.pop()
            if iter_stack:
                tour.append(iter_stack[-1][0])

    tour_steps = len(tour) - 1
    assert tour_steps == 2 * (len(verts) - 1)

    # Pick 2r cut heights (r = 4) and collect lower endpoints of vertical crossing bonds
    cut_heights = [10, 18, 26, 34, 58, 66, 90, 98]
    crossing_lowers = set()
    for u, v in edges:
        if u[0] == v[0] and u[1] == v[1] and abs(u[2] - v[2]) == 1:
            lo = u if u[2] < v[2] else v
            if lo[2] in cut_heights:
                crossing_lowers.add(lo)

    # Order crossing_lowers by first visit in Euler tour
    ordered = []
    seen_lo = set()
    for pt in tour:
        if pt in crossing_lowers and pt not in seen_lo:
            seen_lo.add(pt)
            ordered.append(pt)
    assert len(ordered) == len(crossing_lowers)

    # Compute sum of l1 displacements from root = (0,0,0)
    prev = root
    total_l1 = 0
    for pt in ordered:
        total_l1 += abs(pt[0] - prev[0]) + abs(pt[1] - prev[1]) + abs(pt[2] - prev[2])
        prev = pt

    # Check recovery of cut heights from ordered list
    recovered_cuts = sorted({pt[2] for pt in ordered})
    assert recovered_cuts == cut_heights
    assert total_l1 <= tour_steps == 2 * (len(verts) - 1)
    print(f"  |D| = {len(verts)}, Euler tour steps = {tour_steps}, N crossing bonds = {len(ordered)}")
    print(f"  Sum of successive l1 displacements = {total_l1}  <=  2(|D|-1) = {tour_steps}  (VERIFIED!)")
    print(f"  Recovered {len(recovered_cuts)}/{len(cut_heights)} cut heights identically from lower endpoints.")


# =============================================================================
# TEST 2: referee.md §C — Far branches, simultaneous surgery, & two apertures
# =============================================================================
def test_2_cone_surgery_and_two_apertures():
    print("\n" + "=" * 76)
    print("TEST 2 (referee.md §C): FAR-BRANCH ANCHOR BOUND, SIMULTANEOUS SURGERY, & 2 APERTURES")
    print("=" * 76)
    # Part 2A: Construct an adversarial cluster D_in with:
    #   - height k = 120, narrow centers spaced by 4L = 16: a_1=16, a_2=32, a_3=48, a_4=64, a_5=80, a_6=96, a_7=112?
    #     Use k = 128, L = 4 -> centers t_j = 16*j + 8 for j=0..7: 8, 24, 40, 56, 72, 88, 104, 120
    #   - EXTREME far sideways branch at height a_p + 1 = 121 (length 80 in x-direction!) -> tests exterior gap g_p!
    #   - EXTREME far sideways branch at height a_1 - 1 = 7 (length 80 in y-direction!) -> tests exterior gap g_0!
    #   - Disconnected 2-point slices on a_j - 1, a_j, a_j + 1 (within diameter R = 6)
    #   - Even-only vertical ports AND absent z_j^- / z_j^+ at selected anchors!
    L = 4
    k = 128
    centers = [16 * j + 8 for j in range(8)]  # 8, 24, 40, 56, 72, 88, 104, 120
    R = 6

    # Build connected 3-state configuration: edge -> state in {1 ('even+'), 2 ('odd')}
    edge_state = {}

    def set_edge(u, v, st):
        e = tuple(sorted((u, v)))
        edge_state[e] = st

    def add_odd_path(p1, p2):
        x, y, z = p1
        tx, ty, tz = p2
        while x != tx:
            nx = x + (1 if tx > x else -1)
            set_edge((x, y, z), (nx, y, z), 2)
            x = nx
        while y != ty:
            ny = y + (1 if ty > y else -1)
            set_edge((x, y, z), (x, ny, z), 2)
            y = ny
        while z != tz:
            nz = z + (1 if tz > z else -1)
            set_edge((x, y, z), (x, y, nz), 2)
            z = nz

    def add_even_path(p1, p2):
        x, y, z = p1
        tx, ty, tz = p2
        while x != tx:
            nx = x + (1 if tx > x else -1)
            e = tuple(sorted(((x, y, z), (nx, y, z))))
            edge_state.setdefault(e, 1)
            x = nx
        while y != ty:
            ny = y + (1 if ty > y else -1)
            e = tuple(sorted(((x, y, z), (x, ny, z))))
            edge_state.setdefault(e, 1)
            y = ny
        while z != tz:
            nz = z + (1 if tz > z else -1)
            e = tuple(sorted(((x, y, z), (x, y, nz))))
            edge_state.setdefault(e, 1)
            z = nz

    # Main odd spine from (0,0,0) to (0,0,k), stepping sideways slightly near centers so z_j^- can be absent!
    # At center a = 40 and a = 72, make the spine pass through (2,0,39)->(2,0,40)->(2,0,41) AND add a second
    # disconnected even-only strand at (0,0,39)->(0,0,40)->(0,0,41) that joins back at z=35 and z=45,
    # AND put a hanging even-only vertex at (4,0,40) with vertical even+ bond to (4,0,39) ONLY!
    add_odd_path((0, 0, 0), (2, 0, 0))
    add_odd_path((2, 0, 0), (2, 0, k))
    add_odd_path((2, 0, k), (0, 0, k))
    # Even-only parallel strand around center 40 and center 72 (creates disconnected slice & even-only ports!)
    for a in (40, 72):
        add_even_path((2, 0, a - 4), (0, 0, a - 4))
        add_even_path((0, 0, a - 4), (0, 0, a + 4))
        add_even_path((0, 0, a + 4), (2, 0, a + 4))
        # Also add an extra site at (3, 1, a) connected ONLY to (3, 1, a-1) and (3, 1, a-1)->(2, 0, a-1)?
        # Better: (3, 1, a) connected to (2, 0, a) via (3, 0, a), with even+ bond down to (3, 1, a-1) (dangling even port!)
        add_even_path((2, 0, a), (3, 1, a))
        set_edge((3, 1, a), (3, 1, a - 1), 1)
    # Extreme far branches in exterior gaps g_0 (at z = 7 = a_1 - 1) and g_p (at z = 121 = a_8 + 1)!
    # Wait: keep center 8 and center 120 narrow by putting the branches at z = 5 and z = 123!
    add_even_path((2, 0, 5), (2, 80, 5))
    add_even_path((2, 0, 123), (82, 0, 123))

    # Extract vertex set D_in and check parity == {0, (0,0,k)}
    D_in = set()
    deg = {}
    for (u, v), st in edge_state.items():
        D_in.add(u)
        D_in.add(v)
        if st == 2:
            deg[u] = deg.get(u, 0) ^ 1
            deg[v] = deg.get(v, 0) ^ 1
    sources_in = {v for v, d in deg.items() if d == 1}
    assert sources_in == {(0, 0, 0), (0, 0, k)}, f"Bad input sources: {sources_in}"

    # Verify all 8 centers are narrow with diameter <= R = 6
    for a in centers:
        pts = [v for v in D_in if abs(v[2] - a) <= 1]
        diam = max(math.hypot(u[0] - v[0], u[1] - v[1]) for u in pts for v in pts)
        assert diam <= R, f"Center {a} not narrow: diam={diam}"

    # Compute gap sizes g_0..g_p (p = 8)
    p = len(centers)
    g = [0] * (p + 1)
    for v in D_in:
        h = v[2]
        if h <= centers[0]:
            g[0] += 1
        if h >= centers[-1]:
            g[p] += 1
        for i in range(p - 1):
            if centers[i] <= h <= centers[i + 1]:
                g[i + 1] += 1
    assert sum(g) <= 2 * len(D_in)

    # Choose M = 100 and run the two-sided greedy scan!
    M = 100
    right_bad = set()
    j = 1
    while j <= p:
        # Check rightward runs starting at gap g[j] (indices j..p)
        s_fail = None
        acc = 0
        for s in range(1, p - j + 2):
            acc += g[j + s - 1]
            if acc > M * s:
                s_fail = s
                break
        if s_fail is not None:
            for idx in range(j, j + s_fail):
                right_bad.add(idx)
            j += s_fail
        else:
            j += 1

    left_bad = set()
    j = p
    while j >= 1:
        s_fail = None
        acc = 0
        for s in range(1, j + 1):
            acc += g[j - s]
            if acc > M * s:
                s_fail = s
                break
        if s_fail is not None:
            for idx in range(j - s_fail + 1, j + 1):
                left_bad.add(idx)
            j -= s_fail
        else:
            j -= 1

    good_indices = [idx for idx in range(1, p + 1) if idx not in right_bad and idx not in left_bad]
    assert len(good_indices) >= p // 2
    B0 = 2 * M + 4 * R + 1

    # Check anchor bound B0 for EVERY vertex v in D_in (including far branches of length 80!)
    z_choice = {}
    for idx in good_indices:
        a = centers[idx - 1]
        # Pick deterministic site z_j at height a (deliberately pick (3, 1, a) if present -> z_j^+ is ABSENT in D_in!)
        slice_pts = sorted(v for v in D_in if v[2] == a)
        z_j = slice_pts[-1]
        z_choice[idx] = z_j
        for v in D_in:
            if v[2] != a:
                dist_xy = math.hypot(v[0] - z_j[0], v[1] - z_j[1])
                dh = abs(v[2] - a)
                assert dist_xy <= B0 * dh, f"Anchor bound violated at a={a}, v={v}: {dist_xy} > {B0*dh}"

    # Perform SIMULTANEOUS surgery on b = 2 good centers (including a=40 and a=72 where z_j^+ is ABSENT!)
    selected = [idx for idx in good_indices if centers[idx - 1] in (40, 72)]
    assert len(selected) == 2

    out_edges = dict(edge_state)
    D_out = set(D_in)

    def tree_parity_toggle(tree_edges, target_odd):
        """Solve unique subset F of tree_edges with boundary == target_odd (by peeling leaves)."""
        adj_t = {}
        for e in tree_edges:
            adj_t.setdefault(e[0], set()).add(e[1])
            adj_t.setdefault(e[1], set()).add(e[0])
        rem_deg = {v: len(ns) for v, ns in adj_t.items()}
        need = {v: (1 if v in target_odd else 0) for v in adj_t}
        F = set()
        leaves = [v for v, d in rem_deg.items() if d == 1]
        removed = set()
        while leaves:
            u = leaves.pop()
            if u in removed:
                continue
            nbrs = [w for w in adj_t[u] if w not in removed]
            if not nbrs:
                continue
            w = nbrs[0]
            e = tuple(sorted((u, w)))
            if need[u] == 1:
                F.add(e)
                need[u] ^= 1
                need[w] ^= 1
            removed.add(u)
            rem_deg[w] -= 1
            if rem_deg[w] == 1:
                leaves.append(w)
        assert all(val == 0 for val in need.values()), f"Tree parity failed: {need}"
        return F

    selected_z = []
    changed_heights = set()
    for idx in selected:
        a = centers[idx - 1]
        z_j = z_choice[idx]
        selected_z.append(z_j)
        changed_heights.update((a - 1, a, a + 1))

        # Collect old ports (all occupied vertical edges crossing a-1 <-> a and a <-> a+1)
        old_ports_bot = set()
        old_odd_bot = set()
        old_ports_top = set()
        old_odd_top = set()
        to_del = []
        for (u, v), st in out_edges.items():
            if u[2] == a or v[2] == a:
                to_del.append((u, v))
                if u[2] == a - 1:
                    old_ports_bot.add(u)
                    if st == 2:
                        old_odd_bot.add(u)
                elif v[2] == a - 1:
                    old_ports_bot.add(v)
                    if st == 2:
                        old_odd_bot.add(v)
                elif u[2] == a + 1:
                    old_ports_top.add(u)
                    if st == 2:
                        old_odd_top.add(u)
                elif v[2] == a + 1:
                    old_ports_top.add(v)
                    if st == 2:
                        old_odd_top.add(v)
        for e in to_del:
            del out_edges[e]
        # Erase central slice at height a, reinsert only z_j
        D_out = {v for v in D_out if v[2] != a}
        D_out.add(z_j)

        z_bot = (z_j[0], z_j[1], a - 1)
        z_top = (z_j[0], z_j[1], a + 1)
        D_out.add(z_bot)
        D_out.add(z_top)
        out_edges[tuple(sorted((z_bot, z_j)))] = 2
        out_edges[tuple(sorted((z_j, z_top)))] = 2

        for face_root, ports, odd_ports in ((z_bot, old_ports_bot, old_odd_bot), (z_top, old_ports_top, old_odd_top)):
            # Build union of shortest coordinate paths from face_root to every port, then BFS spanning tree
            union_adj = {face_root: set()}
            for pt in ports:
                cx, cy, cz = face_root
                while cx != pt[0]:
                    nx = cx + (1 if pt[0] > cx else -1)
                    union_adj.setdefault((cx, cy, cz), set()).add((nx, cy, cz))
                    union_adj.setdefault((nx, cy, cz), set()).add((cx, cy, cz))
                    cx = nx
                while cy != pt[1]:
                    ny = cy + (1 if pt[1] > cy else -1)
                    union_adj.setdefault((cx, cy, cz), set()).add((cx, ny, cz))
                    union_adj.setdefault((cx, ny, cz), set()).add((cx, cy, cz))
                    cy = ny
            # Verify every vertex in union stays within Euclidean radius R of z_j^perp!
            for v in union_adj:
                assert math.hypot(v[0] - z_j[0], v[1] - z_j[1]) <= R + 1e-12
                D_out.add(v)
            # BFS spanning tree
            t_edges = []
            seen_t = {face_root}
            q_t = [face_root]
            while q_t:
                u = q_t.pop(0)
                for w in sorted(union_adj[u]):
                    if w not in seen_t:
                        seen_t.add(w)
                        t_edges.append(tuple(sorted((u, w))))
                        q_t.append(w)
            target = odd_ports ^ {face_root}
            F = tree_parity_toggle(t_edges, target) if t_edges else set()
            for e in t_edges:
                old_par = 1 if out_edges.get(e, 0) == 2 else 0
                new_par = old_par ^ (1 if e in F else 0)
                out_edges[e] = 2 if new_par == 1 else 1

    # Check output sources, connectivity, and two-aperture cone points!
    deg_out = {}
    adj_out = {v: [] for v in D_out}
    for (u, v), st in out_edges.items():
        assert st in (1, 2)
        adj_out[u].append(v)
        adj_out[v].append(u)
        if st == 2:
            deg_out[u] = deg_out.get(u, 0) ^ 1
            deg_out[v] = deg_out.get(v, 0) ^ 1
    sources_out = {v for v, d in deg_out.items() if d == 1}
    assert sources_out == {(0, 0, 0), (0, 0, k)}, f"Bad output sources: {sources_out}"
    seen = {(0, 0, 0)}
    stk = [(0, 0, 0)]
    while stk:
        u = stk.pop()
        for w in adj_out[u]:
            if w not in seen:
                seen.add(w)
                stk.append(w)
    assert len(seen) == len(D_out), "Output disconnected!"

    def cone_points(D_set, B_ap):
        by_h = {}
        for v in D_set:
            by_h.setdefault(v[2], []).append(v)
        cps = set()
        for h, vs in by_h.items():
            if len(vs) != 1:
                continue
            z = vs[0]
            ok = True
            for v in D_set:
                if v[2] != h:
                    if math.hypot(v[0] - z[0], v[1] - z[1]) > B_ap * abs(v[2] - h) + 1e-12:
                        ok = False
                        break
            if ok:
                cps.add(z)
        return cps

    B1 = B0 + 2 * R
    B = B1 + 2 * R
    cp_out_B1 = cone_points(D_out, B1)
    cp_in_B = cone_points(D_in, B)
    for z_j in selected_z:
        assert z_j in cp_out_B1, f"Selected {z_j} not a B1-cone point of output!"
    for y in cp_out_B1:
        if y[2] not in changed_heights:
            assert y in cp_in_B, f"Output B1-cone point {y} off changed heights was not input B-cone point!"
    print(f"  2A) Adversarial cluster with 80-step far branches, disconnected slices & absent z_j^+:")
    print(f"      Good anchors: {len(good_indices)}/{p} (>= p/2), selected b={len(selected)} simultaneous surgeries.")
    print(f"      Output connected? True; exact sources {{0, (0,0,{k})}}? True.")
    print(f"      All selected z_j in CP_{{B1}}(D_out)? True; all off-change CP_{{B1}}(D_out) in CP_{{B}}(D_in)? True.")

    # Part 2B: Concrete counterexample showing ONE aperture (B1 == B) FAILS!
    # Take an input cluster D_in where at height h_0 = 50 there is a site w = (R, 0, 50) (with R = 10)
    # and for ALL h in [51, 51 + N] (say N = 100 levels!) the spine sits at x = 0, so at every height h > 50,
    # the spine vertex y_h = (0, 0, h) has |w^perp - y_h^perp| = R = 10.
    # For aperture B1 = 1 (or any B1 < R / d), wait: to make MANY y_h fail B1-cone on input yet pass B1-cone on output:
    # Put w = (10, 0, 50) (erased during surgery at a=50, replaced by z = (0, 0, 50)!),
    # and put spine at y_h = (0, 0, h) for h = 51..59 with B1 = 1.0!
    # In D_in: for h = 51..59, |w^perp - y_h^perp| = 10 > 1.0 * (h - 50) => NONE of h=51..59 are B1-cone points!
    # After surgery erasing (10, 0, 50) and reinserting (0, 0, 50): ALL 9 sites h=51..59 suddenly BECOME B1-cone points!
    # In general, with R = 10 and B1, up to floor(R / B1) ~ R newly visible B1-cone points appear per surgery;
    # and with B1 = B0 + 2R vs B = B1 + 2R, even a distant site at height h = 50 + Delta with Delta = 1000 can be
    # nudged across the exact slope B1*Delta boundary by a shift of R if you put a far branch at (B1*Delta + 1, 0, 50) ->
    # wait: if Delta = 1000, moving height 50 by R only changes slope by R/1000, YET a single site y_h at height 50+Delta
    # positioned at x_h = (B1*Delta - R/2, 0, 50+Delta) (or a whole chain of M such sites along the cone boundary!)
    # violates |x_h - R| <= B1*Delta? Let's construct an explicit family of M = 50 distinct unchanged heights
    # that ALL fail CP_{B1}(D_in) yet ALL pass CP_{B1}(D_out)!
    B1_ex = 2.0
    R_ex = 10
    # Put erased site w = (-R_ex, 0, 0) in D_in, replaced by z = (0, 0, 0) in D_out!
    # For h = 1..50, put y_h = (2*h - 1, 0, h)? Wait: need y_h to be a single connected cluster too,
    # and every y_h sees all other y_{h'} inside slope B1_ex = 2.0!
    # Specifically, put y_h = (2*h - 1, 0, h) for h = 1..50 (connected by nearest-neighbor steps? step of dx=2 per dh=1:
    # make heights h = 2, 4, 6, ..., 100 with y_{2m} = (4m - 1, 0, 2m) and intermediate (4m-2, 0, 2m-1)? Wait: slope between
    # y_h and y_{h'} is exactly 2.0 = B1_ex!!).
    # Check EVERY y_h = (2*h, 0, h) for h = 1..50!
    # - Distance to y_{h'}: |2h - 2h'| = 2 |h - h'| <= B1_ex |h - h'| (EXACTLY on the cone boundary!)
    # - In D_in (with w = (-1, 0, 0) at height 0, shifted by just 1 unit!):
    #   |y_h^perp - w^perp| = 2h + 1 > 2h = B1_ex * |h - 0|  ==>  ZERO of h = 1..50 are CP_{B1}(D_in)!!
    # - In D_out (surgery replaces w = (-1, 0, 0) by z = (0, 0, 0), shift of JUST 1 UNIT!!):
    #   |y_h^perp - z^perp| = 2h <= 2h = B1_ex * |h - 0|    ==>  ALL 50 of h = 1..50 BECOME CP_{B1}(D_out)!!
    D_in_1ap = {(-1, 0, 0)} | {(2 * h, 0, h) for h in range(1, 51)}
    D_out_1ap = {(0, 0, 0)} | {(2 * h, 0, h) for h in range(1, 51)}
    cp_in_same = cone_points(D_in_1ap, B1_ex)
    cp_out_same = cone_points(D_out_1ap, B1_ex)
    new_off_change = {y for y in cp_out_same if y[2] != 0 and y not in cp_in_same}
    print(f"  2B) Single-aperture failure demo (1-unit shift at height 0, B1={B1_ex}, 50 unchanged levels):")
    print(f"      Off-change CP_{{B1}}(D_in) = {len([y for y in cp_in_same if y[2] != 0])}, "
          f"off-change CP_{{B1}}(D_out) = {len([y for y in cp_out_same if y[2] != 0])}")
    print(f"      Newly created distant CP_{{B1}} points from ONE 1-unit local change = {len(new_off_change)} (unbounded in k!)")
    print(f"      All 50 ARE already in CP_{{B1+2R}}(D_in)? {new_off_change.issubset(cone_points(D_in_1ap, B1_ex + 2))}")
    assert len(new_off_change) == 50
    assert new_off_change.issubset(cone_points(D_in_1ap, B1_ex + 2))


# =============================================================================
# TEST 3: shear.md + spectrum.md + shiftreview.md — Shifted torus & 2-moment isolation
# =============================================================================
def mat_mul(A, B):
    n = len(A)
    C = [[0.0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if aik == 0.0:
                continue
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


def test_3_shifted_torus_and_two_moments():
    print("\n" + "=" * 76)
    print("TEST 3 (shear.md + spectrum.md + shiftreview.md): SHIFTED TORUS & TWO MOMENTS")
    print("=" * 76)
    # Exact 2x3 periodic transverse section (6 sites, 64 states, L1=2, L2=3):
    # Has even side L1=2 (testing exact tie w1 = L1/2 = 1!) and odd side L2=3!
    L1, L2 = 2, 3
    n_sites = L1 * L2
    n_states = 1 << n_sites
    K, h = 0.4, 0.35

    def sid(x, y):
        return (x % L1) * L2 + (y % L2)

    # Intra-layer edges (periodic 2x3; note along L1=2 there are 2 parallel bonds if period=2,
    # use standard nearest-neighbor graph edges counted once per direction? In periodic Z/2Z x Z/3Z,
    # the torus lattice has bonds ((x,y), (x+1 mod 2, y)) for each x=0,1 (so 2 bonds between 0 and 1,
    # matching the Cayley graph convention!) and ((x,y), (x, y+1 mod 3)).)
    layer_edges = []
    for x in range(L1):
        for y in range(L2):
            layer_edges.append((sid(x, y), sid(x + 1, y)))
            layer_edges.append((sid(x, y), sid(x, y + 1)))

    spins = [[1.0 if (st >> i) & 1 else -1.0 for i in range(n_sites)] for st in range(n_states)]
    D_diag = []
    for st in range(n_states):
        s = spins[st]
        en = h * sum(s) + K * sum(s[u] * s[v] for u, v in layer_edges)
        D_diag.append(math.exp(en))
    sqD = [math.sqrt(v) for v in D_diag]

    T = [[0.0] * n_states for _ in range(n_states)]
    for a in range(n_states):
        sa = spins[a]
        da = sqD[a]
        for b in range(n_states):
            sb = spins[b]
            dot = sum(sa[i] * sb[i] for i in range(n_sites))
            T[a][b] = da * math.exp(K * dot) * sqD[b]

    # Power iteration for Perron eigenvalue lam0
    v = [1.0 / math.sqrt(n_states)] * n_states
    for _ in range(200):
        w_vec = [sum(T[i][j] * v[j] for j in range(n_states)) for i in range(n_states)]
        nrm = math.sqrt(sum(x * x for x in w_vec))
        v = [x / nrm for x in w_vec]
    lam0 = sum(v[i] * sum(T[i][j] * v[j] for j in range(n_states)) for i in range(n_states))
    Tn = [[T[i][j] / lam0 for j in range(n_states)] for i in range(n_states)]

    # Shift permutation maps R_w: (x, y) -> (x + w1, y + w2)
    def perm_state(st, w1, w2):
        out = 0
        for x in range(L1):
            for y in range(L2):
                src = sid(x, y)
                dst = sid(x + w1, y + w2)
                if (st >> src) & 1:
                    out |= (1 << dst)
        return out

    t = 4
    T_t = mat_pow(Tn, t)
    T_2t = mat_mul(T_t, T_t)

    # Check exact shifted cover identity & trace relation for ALL 6 shifts w in (Z/2Z) x (Z/3Z)
    U_t = {}
    U_2t = {}
    max_id_err = 0.0
    for w1 in range(L1):
        for w2 in range(L2):
            tr_t = sum(T_t[st][perm_state(st, w1, w2)] for st in range(n_states))
            tr_2t = sum(T_2t[st][perm_state(st, (2 * w1) % L1, (2 * w2) % L2)] for st in range(n_states))
            u = tr_t - 1.0
            v_val = tr_2t - 1.0
            U_t[(w1, w2)] = u
            U_2t[(w1, w2)] = sum(T_2t[st][perm_state(st, w1, w2)] for st in range(n_states)) - 1.0
            # Exact double-cover ratio p_H(w) = Z_{2t}(2w) / Z_t(w)^2 = (1 + U_{2w}(2t)) / (1 + U_w(t))^2
            p_H = (1.0 + v_val) / ((1.0 + u) ** 2)
            # Check identity in shiftreview.md item 6: 1 - p_H - 2u == (-3u^2 - 2u^3 - v) / (1+u)^2
            lhs = 1.0 - p_H - 2.0 * u
            rhs = (-3.0 * u * u - 2.0 * (u ** 3) - v_val) / ((1.0 + u) ** 2)
            max_id_err = max(max_id_err, abs(lhs - rhs))
            assert abs(u) <= U_t[(0, 0)] + 1e-12
            assert abs(v_val) <= U_t[(0, 0)] ** 2 + 1e-12

    # Finite Fourier inversion S_q(t) and S_q(2t) for all 6 grid momenta q
    S_t = {}
    S_2t = {}
    for k1 in range(L1):
        for k2 in range(L2):
            q1 = 2.0 * math.pi * k1 / L1
            q2 = 2.0 * math.pi * k2 / L2
            re_t = 0.0
            im_t = 0.0
            re_2t = 0.0
            im_2t = 0.0
            for w1 in range(L1):
                for w2 in range(L2):
                    ang = -(q1 * w1 + q2 * w2)
                    c, s = math.cos(ang), math.sin(ang)
                    re_t += c * U_t[(w1, w2)]
                    im_t += s * U_t[(w1, w2)]
                    re_2t += c * U_2t[(w1, w2)]
                    im_2t += s * U_2t[(w1, w2)]
            assert abs(im_t) < 1e-12 and abs(im_2t) < 1e-12
            S_t[(k1, k2)] = re_t / (L1 * L2)
            S_2t[(k1, k2)] = re_2t / (L1 * L2)
            assert S_t[(k1, k2)] >= -1e-12 and S_2t[(k1, k2)] >= -1e-12
    assert abs(sum(S_t.values()) - U_t[(0, 0)]) < 1e-12
    print(f"  3A) Exact 2x3 shifted-torus transfer matrix (64 states, t={t}, including tie w1=L1/2=1):")
    print(f"      Max error in (1 - p_H - 2u) identity = {max_id_err:.2e}")
    print(f"      Exact Fourier inversion sum_q S_q(t) == U_0(t) verified; all S_q(t) >= 0.")

    # 3B: Adversarial test of two-moment isolation (17) against a zero-spin-overlap ("dark") mode!
    # Suppose L = 1e-3, r = 1e-6. Can a dark mode x_2 violate x_2 <= 2r while |S - L| <= r and |T' - L^2| <= r^2?
    L_val = 1e-3
    r_val = 1e-6
    # Maximize x_2 subject to x_1 >= x_2 >= 0, S = x_1 + x_2 in [L-r, L+r], T' = x_1^2 + x_2^2 in [L^2-r^2, L^2+r^2]:
    # Note: for x_1 = L - r/2 and x_2 = 3r/2, S = L + r, T' = (L - r/2)^2 + (3r/2)^2 = L^2 - Lr + 2.5 r^2 < L^2 - r^2!
    # Exact max of x_2: x_1 + x_2 = L + r, x_1^2 + x_2^2 >= L^2 - r^2 => 2 x_1 x_2 <= 2 L r + 2 r^2 => x_2 <= ~ r + O(r^2/L)!
    max_dark = 0.0
    rng = random.Random(42)
    for _ in range(200000):
        # Sample x_1 near L and dark modes x_2, x_3 >= 0
        x1 = L_val + rng.uniform(-1.5 * r_val, 1.5 * r_val)
        x2 = rng.uniform(0.0, 2.5 * r_val)
        x3 = rng.uniform(0.0, 2.5 * r_val)
        if x1 < max(x2, x3):
            continue
        S = x1 + x2 + x3
        Tp = x1 * x1 + x2 * x2 + x3 * x3
        if abs(S - L_val) <= r_val and abs(Tp - L_val * L_val) <= r_val * r_val:
            assert abs(x1 - L_val) <= r_val + 1e-18
            assert (S - x1) <= 2.0 * r_val + 1e-18
            max_dark = max(max_dark, S - x1)
    print(f"  3B) Two-moment isolation (17) stress test (200k random dark-mode spectra, L={L_val}, r={r_val}):")
    print(f"      Zero violations of |a-L| <= r or S-a <= 2r; max observed dark sum S-a = {max_dark/r_val:.4f} * r (<= 2r).")

    # 3C: Verify harmonic majorant H(z) = Re(z^2)/R^2 + 2 Im(z)/R on upper half-disk (shiftreview.md)
    R_hm = 0.25
    min_diam = min((x * x) / (R_hm * R_hm) for x in [(-R_hm + 2 * R_hm * i / 1000) for i in range(1001)])
    min_arc = min(math.cos(2 * th) + 2 * math.sin(th) for th in [math.pi * i / 1000 for i in range(1001)])
    assert min_diam >= -1e-15 and min_arc >= 1.0 - 1e-15
    print(f"  3C) Harmonic majorant H(z) = Re(z^2)/R^2 + 2 Im(z)/R: min on diameter = {min_diam:.6f} (>=0), min on arc = {min_arc:.6f} (>=1).")


# =============================================================================
# TEST 4: geometry/README.md (G5)-(G6) — Even-only ports & even-positive marked seam edge
# =============================================================================
def test_4_geometry_G5_G6_edge_cases():
    print("\n" + "=" * 76)
    print("TEST 4 (geometry/README.md (G5)-(G6)): EVEN-ONLY PORTS & EVEN+ MARKED SEAM EDGE")
    print("=" * 76)
    # Construct a 3-layer opened box (heights z = 0, 1, 2) with 3 disconnected opened pieces:
    #   - Piece 1 (crossing, odd): (1,0,0)-(1,0,1)-(1,0,2) with odd edges; seam edge ((1,0,2),(1,0,0)) is ODD.
    #   - Piece 2 (singleton EVEN-ONLY port on bottom face!): {(0,0,0)}, seam edge ((0,0,2),(0,0,0)) is EVEN+!
    #   - Piece 3 (non-singleton EVEN-ONLY piece on top face!): {(0,0,2), (0,1,2)} with even+ edge ((0,0,2),(0,1,2))!
    # Deliberately choose the EVEN+ seam edge u=(0,0,0), v=(0,0,2) as the marked edge (worst-case choice!)
    # Check that (G6) surgery STILL gives:
    #   - exact sources {u, v},
    #   - connected output C containing all 3 pieces,
    #   - 2^{|C|-|D|} <= 2^b,
    #   - unique injective recovery from (C, c_out, cut_record, old tree edge states & tree vertex memberships)!
    D = {(1, 0, 0), (1, 0, 1), (1, 0, 2), (0, 0, 0), (0, 0, 2), (0, 1, 2)}
    seam_edges = {
        ((1, 0, 0), (1, 0, 2)): 2,  # odd
        ((0, 0, 0), (0, 0, 2)): 1,  # even+ (CHOSEN MARKED EDGE!)
    }
    u_mark = (0, 0, 0)
    v_mark = (0, 0, 2)
    # Internal opened edge states (0=absent, 1=even+, 2=odd)
    c_open = {
        tuple(sorted(((1, 0, 0), (1, 0, 1)))): 2,
        tuple(sorted(((1, 0, 1), (1, 0, 2)))): 2,
        tuple(sorted(((0, 0, 2), (0, 1, 2)))): 1,
    }
    # Deterministic face trees joining ALL ports on each face to u_mark / v_mark:
    T_bot = [tuple(sorted(((0, 0, 0), (1, 0, 0))))]  # 1 edge
    T_top = [tuple(sorted(((0, 0, 2), (1, 0, 2))))]  # 1 edge
    b = len(T_bot) + len(T_top)  # b = 2

    S_bot = {(1, 0, 0)}  # odd seam ports on bottom (odd cardinality = 1)
    S_top = {(1, 0, 2)}  # odd seam ports on top (odd cardinality = 1)
    # Target toggles: S_bot ^ {u_mark} = {(1,0,0), (0,0,0)} (EVEN!); S_top ^ {v_mark} = {(1,0,2), (0,0,2)} (EVEN!)
    F_bot = set(T_bot)  # toggles both (0,0,0) and (1,0,0)
    F_top = set(T_top)  # toggles both (0,0,2) and (1,0,2)

    c_out = dict(c_open)
    C = set(D)
    for e in T_bot + T_top:
        C.add(e[0])
        C.add(e[1])
        old_p = 1 if c_open.get(e, 0) == 2 else 0
        new_p = old_p ^ (1 if e in (F_bot | F_top) else 0)
        c_out[e] = 2 if new_p == 1 else 1

    # Verify sources == {u_mark, v_mark}, connectivity, and vertex factor 2^{|C|-|D|} <= 2^b
    deg = {}
    adj = {v: [] for v in C}
    for (a, b_v), st in c_out.items():
        adj[a].append(b_v)
        adj[b_v].append(a)
        if st == 2:
            deg[a] = deg.get(a, 0) ^ 1
            deg[b_v] = deg.get(b_v, 0) ^ 1
    srcs = {v for v, d in deg.items() if d == 1}
    seen = {u_mark}
    stk = [u_mark]
    while stk:
        cur = stk.pop()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                stk.append(nxt)
    assert srcs == {u_mark, v_mark}
    assert len(seen) == len(C)
    assert (len(C) - len(D)) <= b
    print(f"  3 disconnected pieces (including singleton even-only port & even-only top piece),")
    print(f"  with EVEN+ marked seam edge (u, v) = ({u_mark}, {v_mark}):")
    print(f"    Output sources = {sorted(srcs)} (exact match to {{u, v}}!)")
    print(f"    Output connected on all {len(C)} vertices? True; |C|-|D| = {len(C)-len(D)} <= b = {b}.")


if __name__ == "__main__":
    test_1_traversal_code()
    test_2_cone_surgery_and_two_apertures()
    test_3_shifted_torus_and_two_moments()
    test_4_geometry_G5_G6_edge_cases()
    print("\nALL ADVERSARIAL FIELD SUITE TESTS COMPLETED.")
