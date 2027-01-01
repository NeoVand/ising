#!/usr/bin/env python3
"""
Round 6 Independent Verification Suite for `output/pdf/ising-spectrum.pdf`
(and read-only cross-checks against `output/ising-spectrum-source.zip`).

Strict stdlib + numpy/scipy only? Wait: uses pure Python stdlib (+ math/cmath)
so it has zero external dependencies and runs fast everywhere!
Wait — let's check if numpy is available; we can keep everything pure stdlib
for small exact tests and use numpy only if present (or pure stdlib throughout!).
Actually pure stdlib + numpy (if available) is great; let's check exact matrix
tests with numpy if installed, falling back cleanly if needed.
"""

from __future__ import annotations

import csv
import hashlib
import io
import itertools
import math
import re
import zipfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ZIP_PATH = ROOT / "output" / "ising-spectrum-source.zip"

try:
    import numpy as np
    HAS_NP = True
except ImportError:
    HAS_NP = False


def banner(title: str) -> None:
    print("\n" + "=" * 78)
    print(title)
    print("=" * 78)


# =============================================================================
# TEST 1: LaTeX Cross-References, Citations, and SHA256SUMS Integrity
# =============================================================================
def test_1_source_bundle_integrity() -> None:
    banner("TEST 1: Source Bundle Integrity (Labels, Refs, Cites, SHA256SUMS)")
    with zipfile.ZipFile(ZIP_PATH) as zf:
        labels, refs, bibkeys, cites = set(), set(), set(), set()
        label_locs = {}
        for name in sorted(zf.namelist()):
            if name.endswith(".tex"):
                txt = zf.read(name).decode("utf-8")
                for m in re.findall(r"\\label\{([^}]+)\}", txt):
                    labels.add(m)
                    label_locs[m] = name
                for m in re.findall(r"\\(?:eq)?ref\{([^}]+)\}", txt):
                    refs.add(m)
                for m in re.findall(r"\\bibitem\{([^}]+)\}", txt):
                    bibkeys.add(m)
                for m in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", txt):
                    for k in m.split(","):
                        cites.add(k.strip())

        missing_labels = sorted(refs - labels)
        unused_labels = sorted(labels - refs)
        missing_bibs = sorted(cites - bibkeys)
        uncited_bibs = sorted(bibkeys - cites)
        print(f"Total labels: {len(labels)}, refs: {len(refs)}, bibitems: {len(bibkeys)}, cited: {len(cites)}")
        print(f"Missing labels: {missing_labels}")
        print(f"Unused labels:  {unused_labels}")
        print(f"Missing bibs:   {missing_bibs}")
        print(f"Uncited bibs:   {uncited_bibs}")
        assert not missing_labels, f"Missing labels: {missing_labels}"
        assert not missing_bibs, f"Missing bibkeys: {missing_bibs}"
        assert not uncited_bibs, f"Uncited bibkeys: {uncited_bibs}"

        # Verify SHA256SUMS
        sums_txt = zf.read("SHA256SUMS").decode("utf-8")
        checked = 0
        mismatches = []
        listed_files = set()
        for line in sums_txt.splitlines():
            line = line.strip()
            if not line:
                continue
            digest, fname = line.split(None, 1)
            fname = fname.lstrip("./")
            listed_files.add(fname)
            actual = hashlib.sha256(zf.read(fname)).hexdigest()
            if actual != digest:
                mismatches.append((fname, digest, actual))
            checked += 1
        unlisted = sorted(set(zf.namelist()) - listed_files - {"SHA256SUMS"})
        print(f"SHA256SUMS checked: {checked} files, mismatches: {len(mismatches)}, unlisted: {unlisted}")
        assert not mismatches, f"SHA256 mismatches: {mismatches}"
        print("PASS: All LaTeX cross-references, citations, and SHA256SUMS verified.")


# =============================================================================
# TEST 2: Lemma 3 (Zero-Field Uniform Size Bound) Exact Identities & Inequalities
# =============================================================================
def _connected_components(n_verts: int, open_edges: list[tuple[int, int]]) -> list[set[int]]:
    parent = list(range(n_verts))
    def find(a: int) -> int:
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for u, v in open_edges:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    comps: dict[int, set[int]] = {}
    for v in range(n_verts):
        comps.setdefault(find(v), set()).add(v)
    return list(comps.values())


def test_2_lemma3_zero_field() -> None:
    banner("TEST 2: Lemma 3 (Zero-Field Size Bound) — Exact Finite-Graph Verification")
    # 5-vertex irregular graph with arbitrary weakened/deleted couplings (h = 0)
    n_verts = 5
    edges = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 2), (1, 3), (2, 4)]
    couplings = [0.31, 0.0, 0.47, 0.23, 0.55, 0.19, 0.41]  # includes K_e = 0 (deleted edge!)

    # 2a. Exact spin-sum vs Lupu-Werner FK source-indicator formula (p. 6)
    def spin_Z(A: set[int]) -> float:
        total = 0.0
        for mask in range(1 << n_verts):
            spins = [1 if (mask >> i) & 1 else -1 for i in range(n_verts)]
            energy = sum(K * spins[u] * spins[v] for (u, v), K in zip(edges, couplings))
            obs = 1
            for a in A:
                obs *= spins[a]
            total += obs * math.exp(energy)
        return total / (2 ** n_verts)

    Z_empty = spin_Z(set())
    sum_K = sum(couplings)
    pref = (2.0 ** (-n_verts)) * math.exp(-sum_K)
    fk_weights = []
    fk_comps = []
    for emask in range(1 << len(edges)):
        open_e = [edges[idx] for idx in range(len(edges)) if (emask >> idx) & 1]
        w = 1.0
        for idx in range(len(edges)):
            if (emask >> idx) & 1:
                w *= (math.exp(2.0 * couplings[idx]) - 1.0)
        comps = _connected_components(n_verts, open_e)
        w *= (2.0 ** len(comps))
        fk_weights.append(w)
        fk_comps.append(comps)
    Z_fk = sum(fk_weights)
    assert abs(pref * Z_fk - Z_empty) < 1e-14, "Z_G != 2^{-|V|} e^{-sum K} Z_FK"
    print(f"2a. Z_G = {Z_empty:.15f}, FK formula = {pref * Z_fk:.15f}, diff = {abs(pref*Z_fk - Z_empty):.2e}")

    max_err_2a = 0.0
    for A in [set(), {0, 1}, {0, 4}, {1, 3}, {0, 1, 2, 4}, {0, 2, 3, 4}]:
        exact_corr = spin_Z(A) / Z_empty
        fk_est = sum(
            w for w, comps in zip(fk_weights, fk_comps)
            if all(len(c & A) % 2 == 0 for c in comps)
        ) / Z_fk
        max_err_2a = max(max_err_2a, abs(exact_corr - fk_est))
    print(f"    Lupu-Werner source-indicator exact match across 6 source sets: max diff = {max_err_2a:.2e}")
    assert max_err_2a < 1e-14

    # 2b. Boundary-ghost path-switching inequality (p. 6):
    #     <sigma_x>_H <= sum_{b in B} <sigma_b>_H <sigma_x sigma_b>_0
    #     and H -> inf gives wired FK connection prob P_wired(x <-> B).
    x_site = 0
    B_set = {3, 4}
    for H in [0.2, 1.0, 5.0, 15.0]:
        Z_H = 0.0
        num_x = 0.0
        num_b = {b: 0.0 for b in B_set}
        for mask in range(1 << n_verts):
            spins = [1 if (mask >> i) & 1 else -1 for i in range(n_verts)]
            energy = sum(K * spins[u] * spins[v] for (u, v), K in zip(edges, couplings))
            energy += H * sum(spins[b] for b in B_set)
            w = math.exp(energy)
            Z_H += w
            num_x += spins[x_site] * w
            for b in B_set:
                num_b[b] += spins[b] * w
        lhs = num_x / Z_H
        rhs = sum((num_b[b] / Z_H) * (spin_Z({x_site, b}) / Z_empty) for b in B_set)
        assert lhs <= rhs + 1e-15, f"Simon bound failed at H={H}: {lhs} > {rhs}"
        if H in (0.2, 15.0):
            print(f"2b. H={H:4.1f}: <sigma_x>_H = {lhs:.12f} <= sum_b <sigma_b>_H <sigma_x sigma_b>_0 = {rhs:.12f}")

    # Check H -> inf matches wired FK P(x <-> B)
    # In wired FK on B, add virtual wiring between all vertices in B.
    wired_num, wired_den = 0.0, 0.0
    for emask in range(1 << len(edges)):
        open_e = [edges[idx] for idx in range(len(edges)) if (emask >> idx) & 1]
        w = 1.0
        for idx in range(len(edges)):
            if (emask >> idx) & 1:
                w *= (math.exp(2.0 * couplings[idx]) - 1.0)
        # Wire B together
        wired_e = open_e + [(3, 4)]
        comps = _connected_components(n_verts, wired_e)
        w *= (2.0 ** len(comps))
        wired_den += w
        if any((x_site in c and (c & B_set)) for c in comps):
            wired_num += w
    p_wired = wired_num / wired_den
    # Exact plus-boundary spin expectation on B (sigma_3 = sigma_4 = +1)
    Z_plus, num_plus = 0.0, 0.0
    for mask in range(1 << n_verts):
        spins = [1 if (mask >> i) & 1 else -1 for i in range(n_verts)]
        if any(spins[b] != 1 for b in B_set):
            continue
        w = math.exp(sum(K * spins[u] * spins[v] for (u, v), K in zip(edges, couplings)))
        Z_plus += w
        num_plus += spins[x_site] * w
    mag_plus = num_plus / Z_plus
    print(f"    Wired FK P(x<->B) = {p_wired:.15f}, <sigma_x>_+ = {mag_plus:.15f}, diff = {abs(p_wired - mag_plus):.2e}")
    assert abs(p_wired - mag_plus) < 1e-14

    # 2c. Two independent free sourceless currents connection identity (p. 7):
    #     P^{empty, empty}(y <-> z in n1 + n2) = <sigma_y sigma_z>^2
    # Use 3-state encoding per edge for total N = n1 + n2? Even more direct:
    # sum over 3-states (0, pos-even, odd) of n1 and n2 independently!
    # Weights for one current: 0 -> 1, pos-even -> cosh(K)-1, odd -> sinh(K).
    w_states = [(1.0, math.cosh(K) - 1.0, math.sinh(K)) for K in couplings]
    # Enumerate valid sourceless currents on the 5-vertex graph
    valid_currents = []
    for st in itertools.product((0, 1, 2), repeat=len(edges)):
        deg = [0] * n_verts
        w = 1.0
        for idx, s in enumerate(st):
            w *= w_states[idx][s]
            if s == 2:
                u, v = edges[idx]
                deg[u] ^= 1
                deg[v] ^= 1
        if w > 0 and all(d == 0 for d in deg):
            supp = [edges[idx] for idx, s in enumerate(st) if s > 0]
            valid_currents.append((w, supp))
    Z_cur = sum(w for w, _ in valid_currents)
    assert abs(Z_cur - Z_empty) < 1e-13
    max_err_2c = 0.0
    for y, z in [(0, 1), (0, 3), (0, 4), (1, 4)]:
        conn_w = 0.0
        for w1, s1 in valid_currents:
            for w2, s2 in valid_currents:
                comps = _connected_components(n_verts, s1 + s2)
                if any((y in c and z in c) for c in comps):
                    conn_w += w1 * w2
        prob = conn_w / (Z_cur * Z_cur)
        sq_corr = (spin_Z({y, z}) / Z_empty) ** 2
        max_err_2c = max(max_err_2c, abs(prob - sq_corr))
    print(f"2c. P^{{empty,empty}}(y<->z in n1+n2) = <sigma_y sigma_z>^2: max diff = {max_err_2c:.2e}")
    assert max_err_2c < 1e-13

    # 2d. Monotone heat-bath FK ordering under partial revelation (p. 7):
    #     On a 4-vertex graph (6 edges), boundary B = {2, 3} with wired vs free vs partial,
    #     verify p_e^free <= p_e^wired for EVERY partial revelation (R, omega_R^free <= omega_R^wired)
    #     and EVERY unrevealed edge e not in R!
    v4 = 4
    e4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    k4 = [0.4, 0.25, 0.35, 0.5, 0.15, 0.3]
    a4 = [math.exp(2.0 * k) - 1.0 for k in k4]

    def fk_table(wired_pairs: list[tuple[int, int]]) -> list[float]:
        tbl = []
        for em in range(1 << len(e4)):
            oe = [e4[i] for i in range(len(e4)) if (em >> i) & 1]
            w = 1.0
            for i in range(len(e4)):
                if (em >> i) & 1:
                    w *= a4[i]
            comps = _connected_components(v4, oe + wired_pairs)
            tbl.append(w * (2.0 ** len(comps)))
        return tbl

    tbl_free = fk_table([])
    tbl_wired = fk_table([(2, 3)])
    checks_2d = 0
    for rmask in range(1, (1 << len(e4)) - 1):  # nonempty proper revealed subset R
        unrev = [i for i in range(len(e4)) if not ((rmask >> i) & 1)]
        rev_bits = [i for i in range(len(e4)) if (rmask >> i) & 1]
        # Build conditional marginals for every state on R
        def cond_probs(tbl: list[float], rstate: int) -> dict[int, float]:
            tot = 0.0
            open_tot = {e: 0.0 for e in unrev}
            for em, w in enumerate(tbl):
                if (em & rmask) == rstate:
                    tot += w
                    for e in unrev:
                        if (em >> e) & 1:
                            open_tot[e] += w
            return {e: open_tot[e] / tot for e in unrev}

        # Check all ordered pairs omega_R^free <= omega_R^wired
        r_states = []
        for bits in itertools.product((0, 1), repeat=len(rev_bits)):
            st = 0
            for b, idx in zip(bits, rev_bits):
                if b:
                    st |= (1 << idx)
            r_states.append(st)
        free_cache = {st: cond_probs(tbl_free, st) for st in r_states}
        wired_cache = {st: cond_probs(tbl_wired, st) for st in r_states}
        for s1 in r_states:
            for s2 in r_states:
                if (s1 & s2) == s1:  # s1 <= s2 bitwise
                    for e in unrev:
                        assert free_cache[s1][e] <= wired_cache[s2][e] + 1e-14
                        checks_2d += 1
    print(f"2d. Monotone FK heat-bath ordering under partial revelation: {checks_2d} pairs checked, 0 violations.")
    print("PASS: All Lemma 3 zero-field identities and inequalities verified exactly.")


# =============================================================================
# TEST 3: Proposition 4 (Directional Ratio & c(v) at Nonzero Slope v != 0)
# =============================================================================
def test_3_proposition4_directional() -> None:
    banner("TEST 3: Proposition 4 — Nonzero-Slope c(v) & Spin Ratio A(i*theta)")
    # Explicit even analytic dispersion on R^2:
    # omega(q1, q2) = m + 0.5*d*(q1^2 + q2^2) + a*(q1^4 + q2^4) + b*q1^2*q2^2
    m = 1.2
    d = 0.8
    a = -0.05
    b = 0.03
    v1, v2 = 0.14, 0.09

    def omega(q1: complex, q2: complex) -> complex:
        return m + 0.5 * d * (q1**2 + q2**2) + a * (q1**4 + q2**4) + b * (q1**2) * (q2**2)

    # H_*(theta) = m - omega(i*theta) = 0.5*d*(t1^2+t2^2) - a*(t1^4+t2^4) - b*t1^2*t2^2
    # grad H_*(theta) = v => d*t1 - 4*a*t1^3 - 2*b*t1*t2^2 = v1, etc.
    t1, t2 = v1 / d, v2 / d
    for _ in range(40):
        f1 = d * t1 - 4 * a * t1**3 - 2 * b * t1 * t2**2 - v1
        f2 = d * t2 - 4 * a * t2**3 - 2 * b * t1**2 * t2 - v2
        j11 = d - 12 * a * t1**2 - 2 * b * t2**2
        j12 = -4 * b * t1 * t2
        j22 = d - 12 * a * t2**2 - 2 * b * t1**2
        det = j11 * j22 - j12 * j12
        t1 -= (j22 * f1 - j12 * f2) / det
        t2 -= (-j12 * f1 + j11 * f2) / det

    # Check saddle equation grad_q omega(i*theta) = i*v
    # d omega / dq1 = d*q1 + 4*a*q1^3 + 2*b*q1*q2^2
    q1s, q2s = 1j * t1, 1j * t2
    grad1 = d * q1s + 4 * a * q1s**3 + 2 * b * q1s * q2s**2
    grad2 = d * q2s + 4 * a * q2s**3 + 2 * b * q1s**2 * q2s
    assert abs(grad1 - 1j * v1) < 1e-14 and abs(grad2 - 1j * v2) < 1e-14

    zeta = (omega(q1s, q2s) + t1 * v1 + t2 * v2).real
    # Hessian of omega at i*theta (= Hessian of H_* at theta = J(v)^{-1}):
    H11 = (d + 12 * a * q1s**2 + 2 * b * q2s**2).real
    H12 = (4 * b * q1s * q2s).real
    H22 = (d + 12 * a * q2s**2 + 2 * b * q1s**2).real
    detH = H11 * H22 - H12 * H12
    # Covariance J(v) = H^{-1}
    J11 = H22 / detH
    J12 = -H12 / detH
    J22 = H11 / detH
    detJ = 1.0 / detH

    # Exact 3rd & 4th derivatives of omega at q = i*theta:
    # D^3 omega(i*theta)[y^3] = c30 y1^3 + 3 c21 y1^2 y2 + 3 c12 y1 y2^2 + c03 y2^3
    # where c_{ijk} = partial_i partial_j partial_k omega(i*theta)
    w111 = 24 * a * q1s            # purely imaginary!
    w112 = 4 * b * q2s             # purely imaginary!
    w122 = 4 * b * q1s
    w222 = 24 * a * q2s
    # D^4 omega(i*theta)[y^4] = 24 a y1^4 + 24 b y1^2 y2^2 + 24 a y2^4 (exact constants!)

    # Exact Gaussian moments for Y = (Y1, Y2) ~ N(0, J) via Isserlis/Wick:
    def gauss_moment(p: int, q: int) -> float:
        """Exact E[Y1^p Y2^q] for centered bivariate normal with cov [[J11, J12], [J12, J22]]."""
        if (p + q) % 2 == 1:
            return 0.0
        # Recursive Isserlis formula
        vars_list = [0] * p + [1] * q
        cov = ((J11, J12), (J12, J22))
        memo: dict[tuple[int, int], float] = {(0, 0): 1.0}
        def wick(a0: int, a1: int) -> float:
            key = (a0, a1)
            if key in memo:
                return memo[key]
            if a0 > 0:
                res = 0.0
                if a0 >= 2:
                    res += (a0 - 1) * cov[0][0] * wick(a0 - 2, a1)
                if a1 >= 1:
                    res += a1 * cov[0][1] * wick(a0 - 1, a1 - 1)
            else:
                res = (a1 - 1) * cov[1][1] * wick(0, a1 - 2)
            memo[key] = res
            return res
        return wick(p, q)

    E_D4 = (
        24 * a * gauss_moment(4, 0)
        + 24 * b * gauss_moment(2, 2)
        + 24 * a * gauss_moment(0, 4)
    )
    # D^3[Y^3] = w111 Y1^3 + 3 w112 Y1^2 Y2 + 3 w122 Y1 Y2^2 + w222 Y2^3
    coeffs3 = [(3, 0, w111), (2, 1, 3 * w112), (1, 2, 3 * w122), (0, 3, w222)]
    E_D3_sq = 0j
    for p1, q1_p, c1 in coeffs3:
        for p2, q2_p, c2 in coeffs3:
            E_D3_sq += c1 * c2 * gauss_moment(p1 + p2, q1_p + q2_p)
    assert abs(E_D3_sq.imag) < 1e-14 and E_D3_sq.real < 0, "Algebraic square of purely imaginary D^3 must be real < 0!"

    c_v_prop4 = -E_D4 / 24.0 + E_D3_sq.real / 72.0
    c_v_wrong_sign = -E_D4 / 24.0 - E_D3_sq.real / 72.0  # what you'd get if you mistakenly took |D^3|^2!

    # Now evaluate the exact 2D integral I_n(v) = int_{[-a_box, a_box]^2} e^{-n(omega(q)-i q.v)} d^2q / (2pi)^2
    # shifted to q = i*theta + u (exponentially small side difference!).
    # Also evaluate spin integral C_n(v) with even analytic A(q) = 1.5 - 0.2*(q1^2 + q2^2) + 0.07*q1^2*q2^2.
    def spin_A(q1: complex, q2: complex) -> complex:
        return 1.5 - 0.2 * (q1**2 + q2**2) + 0.07 * (q1**2) * (q2**2)

    A_saddle = spin_A(q1s, q2s)
    assert abs(A_saddle.imag) < 1e-15 and A_saddle.real > 0

    def eval_integrals(n: int) -> tuple[float, float]:
        # Integrate y in [-R, R]^2 with y = sqrt(n)*(q - i*theta), midpoint rule (exponentially convergent!)
        R = 9.0
        M = 120
        h_step = 2.0 * R / M
        xs = [-R + (k + 0.5) * h_step for k in range(M)]
        s_unit = 0j
        s_spin = 0j
        inv_sqn = 1.0 / math.sqrt(n)
        for y1 in xs:
            q1 = q1s + y1 * inv_sqn
            for y2 in xs:
                q2 = q2s + y2 * inv_sqn
                phase = n * (omega(q1, q2) - 1j * (q1 * v1 + q2 * v2) - zeta)
                val = complex(math.cos(-phase.imag), math.sin(-phase.imag)) * math.exp(-phase.real)
                s_unit += val
                s_spin += spin_A(q1, q2) * val
        jac = (h_step * h_step) / (n * (2.0 * math.pi) ** 2)
        return (s_unit * jac).real, (s_spin * jac).real

    lead_pref = math.sqrt(detJ) / (2.0 * math.pi)
    print(f"Saddle theta = ({t1:.10f}, {t2:.10f}), zeta(v) = {zeta:.10f}")
    print(f"E[D^4] = {E_D4:.10f}, algebraic E[(D^3)^2] = {E_D3_sq.real:.10f} (< 0!)")
    print(f"Proposition 4 c(v)      = {c_v_prop4:.12f}")
    print(f"Wrong-sign |D^3|^2 c(v) = {c_v_wrong_sign:.12f}")
    prev_c_err = None
    for n in [200, 400, 800, 1600]:
        I_n, C_n = eval_integrals(n)
        scaled = (n * I_n) / lead_pref  # = 1 + c(v)/n + O(n^{-2})
        c_est = n * (scaled - 1.0)
        ratio = C_n / I_n  # equals (2*A*C)/(d_n) since d_n = 2*A*I_n!
        spin_err = ratio - A_saddle.real
        print(f"  n={n:4d}: n*(scaled-1) = {c_est:.12f} (diff={c_est - c_v_prop4:+.3e}), "
              f"ratio - A(i*theta) = {spin_err:+.3e} (n*err = {n*spin_err:+.6f})")
        prev_c_err = abs(c_est - c_v_prop4)
    assert prev_c_err is not None and prev_c_err < 1e-3
    # 2-step Richardson extrapolation from n=400, 800, 1600 eliminates both O(1/n) and O(1/n^2)!
    I400, _ = eval_integrals(400)
    I800, _ = eval_integrals(800)
    I1600, _ = eval_integrals(1600)
    c400 = 400 * (400 * I400 / lead_pref - 1.0)
    c800 = 800 * (800 * I800 / lead_pref - 1.0)
    c1600 = 1600 * (1600 * I1600 / lead_pref - 1.0)
    r1_a = 2 * c800 - c400
    r1_b = 2 * c1600 - c800
    c_rich2 = (4 * r1_b - r1_a) / 3.0
    print(f"2-step Richardson c(v) = {c_rich2:.12f}, diff from Prop 4 = {abs(c_rich2 - c_v_prop4):.2e}")
    assert abs(c_rich2 - c_v_prop4) < 1e-8
    print("PASS: Proposition 4 c(v) (including algebraic square sign!) and A(i*theta) + O(1/n) verified.")


# =============================================================================
# TEST 4 & 5: Exact 3x3 Transfer Matrix — Props 5 & 6, Orbit Formula,
#             Symmetry-Excluded Mode, Burnside Counts, and CSV Audit
# =============================================================================
def build_3x3_transfer(K: float, h: float):
    assert HAS_NP, "numpy required for 512x512 exact diagonalization"
    n = 3
    N = n * n
    dim = 1 << N
    # Bit ordering: site (r, c) -> r*3 + c
    def idx(r: int, c: int) -> int:
        return (r % n) * n + (c % n)

    # Diagonal energy E(sigma) = sum_{<x,y> in-plane} K s_x s_y + h sum s_x
    E = np.zeros(dim, dtype=np.float64)
    W_unlike = np.zeros(dim, dtype=np.int32)
    M_minus = np.zeros(dim, dtype=np.int32)
    for mask in range(dim):
        # bit = 1 => spin +1, bit = 0 => spin -1
        m_neg = N - mask.bit_count()
        M_minus[mask] = m_neg
        w_un = 0
        for r in range(n):
            for c in range(n):
                b = (mask >> idx(r, c)) & 1
                if b != ((mask >> idx(r + 1, c)) & 1):
                    w_un += 1
                if b != ((mask >> idx(r, c + 1)) & 1):
                    w_un += 1
        W_unlike[mask] = w_un
        E[mask] = K * (2 * N - 2 * w_un) + h * (N - 2 * m_neg)

    # Exact transfer matrix T_{s, s'} = exp((E(s)+E(s'))/2 + K sum s_i s'_i)
    # Build via Kronecker product for axial part!
    ax = np.array([[math.exp(K), math.exp(-K)], [math.exp(-K), math.exp(K)]], dtype=np.float64)
    Ax = ax
    for _ in range(N - 1):
        Ax = np.kron(Ax, ax)
    half_E = np.exp(0.5 * E)
    T = (half_E[:, None] * Ax) * half_E[None, :]
    return T, W_unlike, M_minus


def test_4_and_5_props56_and_sec10() -> None:
    banner("TEST 4 & 5: Propositions 5 & 6, Orbit Formula, Symmetry Mode, Sec 10 CSV Audit")

    # 5b. Exact Burnside counts for D4 x (Z/nZ)^2 invariant orbits (n=3,4,5) and full Z_5^2 orbits
    def burnside_d4_torus(n: int) -> tuple[int, int]:
        N = n * n
        def act_perm(tx: int, ty: int, rot: int, flip: int) -> list[int]:
            perm = []
            for x in range(n):
                for y in range(n):
                    nx, ny = x, y
                    if flip:
                        nx = (-nx) % n
                    for _ in range(rot):
                        nx, ny = (-ny) % n, nx
                    nx = (nx + tx) % n
                    ny = (ny + ty) % n
                    perm.append(nx * n + ny)
            return perm

        def n_cycles(perm: list[int]) -> int:
            seen = [False] * len(perm)
            cyc = 0
            for i in range(len(perm)):
                if not seen[i]:
                    cyc += 1
                    cur = i
                    while not seen[cur]:
                        seen[cur] = True
                        cur = perm[cur]
            return cyc

        tot_d4 = 0
        tot_tr = 0
        for tx in range(n):
            for ty in range(n):
                c0 = n_cycles(act_perm(tx, ty, 0, 0))
                tot_tr += 1 << c0
                for rot in range(4):
                    for flip in range(2):
                        c = n_cycles(act_perm(tx, ty, rot, flip))
                        tot_d4 += 1 << c
        assert tot_d4 % (8 * N) == 0 and tot_tr % N == 0
        return tot_d4 // (8 * N), tot_tr // N

    d4_dims = {n: burnside_d4_torus(n) for n in (3, 4, 5)}
    print("5b. Burnside orbit counts (D4-inv, trans-inv):")
    for n, (d4, tr) in d4_dims.items():
        print(f"    n={n}: square-invariant = {d4}, translation-invariant = {tr}")
    assert d4_dims[3][0] == 26 and d4_dims[4][0] == 805 and d4_dims[5][0] == 172112
    assert d4_dims[3][1] == 64 and d4_dims[5][1] == 1342208

    if HAS_NP:
        # 5a. Verify T = e^{(3K+h)N} D prod_i (I + e^{-2K} X_i) D and (sum X_i) S_j = (N-j) S_{j+1} + j S_{j-1}
        K_test = 0.5 * math.log(7.0 / 4.0)
        h_test = 0.13
        T, W_unlike, M_minus = build_3x3_transfer(K_test, h_test)
        N = 9
        dim = 512
        D_diag = np.exp(-K_test * W_unlike - h_test * M_minus)
        # Apply prod_i (I + e^{-2K} X_i) via 9 butterfly passes to Identity
        M_mat = np.eye(dim, dtype=np.float64)
        e2k = math.exp(-2.0 * K_test)
        for bit in range(N):
            step = 1 << bit
            # Flip bit
            idx_all = np.arange(dim)
            M_mat = M_mat + e2k * M_mat[idx_all ^ step]
        T_fact = math.exp((3.0 * K_test + h_test) * N) * (D_diag[:, None] * M_mat) * D_diag[None, :]
        rel_diff_T = np.max(np.abs(T - T_fact)) / np.max(np.abs(T))
        print(f"5a. Exact 512x512 T vs e^((3K+h)N) D prod(I+e^-2K X_i) D: rel diff = {rel_diff_T:.2e}")
        assert rel_diff_T < 1e-14

        # Check (sum X_i) S_j = (N-j) S_{j+1} + j S_{j-1} on a random vector v in R^512
        rng = np.random.default_rng(42)
        v0 = rng.normal(size=dim)
        # Compute S_j v0 explicitly by averaging over all subsets of size j
        S_v = {}
        for j in range(N + 1):
            acc = np.zeros(dim, dtype=np.float64)
            cnt = 0
            for comb in itertools.combinations(range(N), j):
                flip_mask = 0
                for b in comb:
                    flip_mask |= (1 << b)
                acc += v0[np.arange(dim) ^ flip_mask]
                cnt += 1
            S_v[j] = acc / cnt
        def apply_sum_X(vec):
            out = np.zeros_like(vec)
            idx_all = np.arange(dim)
            for b in range(N):
                out += vec[idx_all ^ (1 << b)]
            return out
        max_rec_err = 0.0
        for j in range(N + 1):
            lhs = apply_sum_X(S_v[j])
            rhs = np.zeros(dim)
            if j < N:
                rhs += (N - j) * S_v[j + 1]
            if j > 0:
                rhs += j * S_v[j - 1]
            max_rec_err = max(max_rec_err, float(np.max(np.abs(lhs - rhs))))
        print(f"    Orbit recurrence (sum X_i) S_j = (N-j) S_{{j+1}} + j S_{{j-1}}: max err = {max_rec_err:.2e}")
        assert max_rec_err < 1e-13

        # 5c. Exact symmetry-excluded mode on 3x3 (column minus row indicator)
        def permute_vec(vec, fn):
            out = np.zeros_like(vec)
            for mask in range(dim):
                nmask = 0
                for r in range(3):
                    for c in range(3):
                        if (mask >> (r * 3 + c)) & 1:
                            nr, nc = fn(r, c)
                            nmask |= (1 << ((nr % 3) * 3 + (nc % 3)))
                out[nmask] = vec[mask]
            return out

        psi = np.zeros(dim, dtype=np.float64)
        for mask in range(dim):
            minus_sites = [(r, c) for r in range(3) for c in range(3) if not ((mask >> (r * 3 + c)) & 1)]
            in_col = len({c for _, c in minus_sites}) <= 1
            in_row = len({r for r, _ in minus_sites}) <= 1
            psi[mask] = (1.0 if in_col else 0.0) - (1.0 if in_row else 0.0)
        assert np.linalg.norm(psi) > 0
        # Check translation invariance, 90-deg rotation (-1), axial reflection (+1), axis swap (-1)
        assert np.max(np.abs(permute_vec(psi, lambda r, c: (r + 1, c)) - psi)) == 0.0
        assert np.max(np.abs(permute_vec(psi, lambda r, c: (r, c + 1)) - psi)) == 0.0
        assert np.max(np.abs(permute_vec(psi, lambda r, c: (-c, r)) + psi)) == 0.0
        assert np.max(np.abs(permute_vec(psi, lambda r, c: (-r, c)) - psi)) == 0.0
        assert np.max(np.abs(permute_vec(psi, lambda r, c: (c, r)) + psi)) == 0.0
        # Check T preserves the (trans-inv, swap-odd) subspace and orthogonal to F*g
        Tpsi = T @ psi
        assert np.max(np.abs(permute_vec(Tpsi, lambda r, c: (c, r)) + Tpsi)) < 1e-12 * np.linalg.norm(Tpsi)
        evals, evecs = np.linalg.eigh(T)
        g_vec = evecs[:, -1]
        if g_vec[0] < 0:
            g_vec = -g_vec
        F_diag = np.array([(N - 2 * m_neg) / 3.0 for m_neg in M_minus], dtype=np.float64)
        Fg = F_diag * g_vec
        overlap = abs(float(np.dot(psi, Fg)))
        print(f"5c. Symmetry-excluded mode (n=3): ||psi||={np.linalg.norm(psi):.4f}, "
              f"rot90=-1, refl=+1, swap=-1, |<psi, Fg>|={overlap:.2e}")
        assert overlap < 1e-14

        # 4a. Proposition 5 full verification on exact 3x3 transfer matrix
        # Build translation matrices R_w
        R_perms = {}
        for wx in range(3):
            for wy in range(3):
                p = np.zeros(dim, dtype=np.int32)
                for mask in range(dim):
                    nmask = 0
                    for r in range(3):
                        for c in range(3):
                            if (mask >> (r * 3 + c)) & 1:
                                nr, nc = (r + wx) % 3, (c + wy) % 3
                                nmask |= (1 << (nr * 3 + nc))
                    p[mask] = nmask
                R_perms[(wx, wy)] = p

        print("4a. Proposition 5 (Three-Length Interval) exact check on n=3, K=0.5*log(7/4):")
        for h_val in [0.01, 0.05, 0.25]:
            T, _, _ = build_3x3_transfer(K_test, h_val)
            T3 = T @ T @ T
            T6 = T3 @ T3
            T12 = T6 @ T6
            # Shifted physical traces Tr(T^t R_w)
            tr_w = {}
            for t, M in [(3, T3), (6, T6), (12, T12)]:
                for w, perm in R_perms.items():
                    tr_w[(t, w)] = float(np.sum(M[np.arange(dim), perm]))
            # Momentum Fourier averages Z_q(t) = (1/9) sum_w e^{-iq.w} Tr(T^t R_w)
            qs = [(qx, qy) for qx in range(3) for qy in range(3)]
            Zq = {}
            for t in (3, 6, 12):
                for q in qs:
                    val = sum(
                        math.cos(2 * math.pi * (q[0] * w[0] + q[1] * w[1]) / 3.0) * tr_w[(t, w)]
                        for w in R_perms
                    ) / 9.0
                    Zq[(q, t)] = val
            # Exact spectrum by sector (project T onto momentum sectors)
            evals_all, evecs_all = np.linalg.eigh(T)
            lam0 = float(evals_all[-1])
            x = lam0 ** 3
            # Check sector-by-sector exact S_q(t) and rho_n(q)^3
            P_band_exact_sum = 0.0
            S_exact = {}
            Tp_exact = {}
            Q12_exact = {}
            a_exact = {}
            for q in qs:
                # Projector onto sector q: P_q = (1/9) sum_w e^{-iq.w} R_w
                Pq = np.zeros((dim, dim), dtype=np.complex128)
                for w, perm in R_perms.items():
                    phase = complex(
                        math.cos(-2 * math.pi * (q[0] * w[0] + q[1] * w[1]) / 3.0),
                        math.sin(-2 * math.pi * (q[0] * w[0] + q[1] * w[1]) / 3.0),
                    )
                    Pq[perm, np.arange(dim)] += phase / 9.0
                # Orthonormal basis for range of Pq via SVD/eigh of Hermitian projector
                w_p, v_p = np.linalg.eigh(Pq)
                basis = v_p[:, w_p > 0.5]
                Tq = basis.conj().T @ T @ basis
                ev_q = np.linalg.eigvalsh(Tq)[::-1]
                ratios = ev_q / lam0
                if q == (0, 0):
                    assert abs(ratios[0] - 1.0) < 1e-12
                    ratios = ratios[1:]
                S_exact[q] = float(np.sum(ratios ** 3))
                Tp_exact[q] = float(np.sum(ratios ** 6))
                Q12_exact[q] = float(np.sum(ratios ** 12))
                a_exact[q] = float(ratios[0] ** 3)
                P_band_exact_sum += a_exact[q]
            P_band = math.log(lam0) / 9.0 - 2.0 * P_band_exact_sum / 27.0

            ell = math.sqrt(Zq[((0, 0), 12)] / Zq[((0, 0), 6)])
            u = Zq[((0, 0), 12)] ** 0.25
            assert ell <= x + 1e-12 * x and x <= u + 1e-12 * x

            g_val = Tp_exact[(0, 0)]
            j_val = Q12_exact[(0, 0)]
            assert j_val <= g_val + 1e-14 and j_val <= g_val * g_val + 1e-14
            assert math.log(u / ell) <= g_val + 0.5 * j_val + 1e-14

            b_lo_sum, b_hi_sum = 0.0, 0.0
            for q in qs:
                dq = 1.0 if q == (0, 0) else 0.0
                sp = Zq[(q, 3)] / ell - dq
                tm = max(0.0, Zq[(q, 6)] / (u * u) - dq)
                tp = Zq[(q, 6)] / (ell * ell) - dq
                assert Zq[(q, 6)] / (u * u) - dq > 0.0  # verify max(0,.) never triggers!
                bq_lo = tm / sp
                bq_hi = min(sp, math.sqrt(tp))
                S, Tp, a = S_exact[q], Tp_exact[q], a_exact[q]
                assert bq_lo <= a + 1e-12 and a <= bq_hi + 1e-12
                assert sp - S <= (S + dq) * g_val + 1e-12
                assert Tp - tm <= (Tp + dq) * j_val + 1e-12
                assert (bq_hi - bq_lo) <= 2 * (sp - S) + 2 * (S - a) + (a + dq / S) * j_val + 1e-12
                b_lo_sum += bq_lo
                b_hi_sum += bq_hi

            P_lo = (math.log(ell) - 2.0 * b_hi_sum) / 27.0
            P_hi = (math.log(u) - 2.0 * b_lo_sum) / 27.0
            actual_width = P_hi - P_lo
            U_val = sum(S_exact.values())
            B_val = P_band_exact_sum
            explicit_width_bound = (
                g_val + 0.5 * j_val + 4 * (U_val + 1) * g_val
                + 4 * (U_val - B_val) + 2 * B_val * j_val + 2 * g_val
            ) / 27.0
            assert P_lo <= P_band + 1e-13 and P_band <= P_hi + 1e-13
            assert actual_width <= explicit_width_bound + 1e-13
            print(f"    h={h_val:4.2f}: P_band={P_band:.10f} in [{P_lo:.10f}, {P_hi:.10f}], "
                  f"width={actual_width:.3e} <= bound={explicit_width_bound:.3e}")

            # 4b. Proposition 6 single-doubling check on 3x3x3 -> 3x3x6:
            # p_H = Z_6(0) / Z_3(0)^2 >= (1 - q_3)^9, q_3 = (cosh h)^{-6}
            p_H_0 = tr_w[(6, (0, 0))] / (tr_w[(3, (0, 0))] ** 2)
            q3 = math.cosh(h_val) ** (-6)
            lb_prop6 = (1.0 - q3) ** 9
            assert lb_prop6 <= p_H_0 <= 1.0 + 1e-12
            if h_val == 0.25:
                print(f"4b. Prop 6 single doubling (3x3x3, h=0.25): p_H = {p_H_0:.10f} >= (1-q_3)^9 = {lb_prop6:.10f}")

        # Exact integer-arithmetic check of integers.csv (ALL 66 cases, including high h where float64 cancels!)
        with zipfile.ZipFile(ZIP_PATH) as zf:
            int_rows = list(csv.DictReader(io.StringIO(zf.read("integers.csv").decode())))
            sec_rows = list(csv.DictReader(io.StringIO(zf.read("sectors.csv").decode())))
        assert len(int_rows) == 66
        # Verify exact Proposition 5 inequalities using exact rational arithmetic on integers.csv (no cancellation!)
        for ir, sr in zip(int_rows, sec_rows):
            z00_3, z00_6, z00_12 = int(ir["Z00_3"]), int(ir["Z00_6"]), int(ir["Z00_12"])
            # Exact rational check: ell^2 = Z00_12 / Z00_6, u^4 = Z00_12
            # Verify ell^4 <= u^4 iff Z00_12^2 / Z00_6^2 <= Z00_12 iff Z00_12 <= Z00_6^2!
            assert z00_12 <= z00_6 * z00_6
            # Verify t_- > 0 at q=0: Z00_6 / u^2 > 1 iff Z00_6^2 > Z00_12 (strict!)
            assert z00_6 * z00_6 > z00_12
        print("    Exact integer check on all 66 models in integers.csv: ell < u and t_- > 0 strictly verified.")

    # 4b (continued). Proposition 6 on exact 1D Ising (exact pressure P_1D known!)
    print("4b. Prop 6 exact 1D analogue check (p_n - P_1D <= (1/(2n)) sum 2^{-j} [-log(1 - q_n^{2^j})]):")
    for K1, h1 in [(0.3, 0.4), (0.8, 0.25), (1.2, 0.6)]:
        c = math.exp(K1) * math.cosh(h1)
        s = math.sqrt(math.exp(2 * K1) * math.sinh(h1) ** 2 + math.exp(-2 * K1))
        lam_p, lam_m = c + s, c - s
        P_1d = math.log(lam_p)
        for n1 in (3, 6):
            p_n_1d = math.log(lam_p**n1 + lam_m**n1) / n1
            qn = math.cosh(h1) ** (-2 * n1)
            rhs_series = sum((2.0 ** (-j)) * (-math.log(1.0 - qn ** (2**j))) for j in range(30)) / (2 * n1)
            rhs_simple = -math.log(1.0 - qn) / n1
            assert 0.0 <= p_n_1d - P_1d <= rhs_series <= rhs_simple
        print(f"    1D (K={K1}, h={h1}): exact drop (n=6) = {p_n_1d - P_1d:.3e} <= series = {rhs_series:.3e} <= simple = {rhs_simple:.3e}")

    # 5d. Audit EVERY numerical claim in Section 10 against CSVs in source zip
    with zipfile.ZipFile(ZIP_PATH) as zf:
        diag = list(csv.DictReader(io.StringIO(zf.read("layers/diagnostics.csv").decode())))
        sep = list(csv.DictReader(io.StringIO(zf.read("layers/separation.csv").decode())))
        ind = list(csv.DictReader(io.StringIO(zf.read("layers/independent_spectrum.csv").decode())))
        ind_sep = list(csv.DictReader(io.StringIO(zf.read("layers/independent.csv").decode())))
        ind_sym = list(csv.DictReader(io.StringIO(zf.read("layers/independent_symmetry.csv").decode())))
        sec = list(csv.DictReader(io.StringIO(zf.read("sectors.csv").decode())))

        # Check 5x5 at h = 0.022
        r022 = [r for r in diag if abs(float(r["n"]) - 5.0) < 1e-9 and abs(float(r["h"]) - 0.022) < 1e-12][0]
        f1_022, f2_022 = float(r022["f1"]), float(r022["f2"])
        E1_022, E2_022 = float(r022["E1"]), float(r022["E2"])
        pair_spin_022 = f1_022 / (f1_022 + f2_022)
        pair_tr5_022 = 1.0 / (1.0 + math.exp(-5.0 * (E2_022 - E1_022)))
        print(f"5d. n=5, h=0.022: f1={f1_022:.6f} (text: 0.001055), f2={f2_022:.5f} (text: 0.93248), "
              f"pair_spin={100*pair_spin_022:.3f}% (text: 0.113%), pair_tr5={100*pair_tr5_022:.2f}% (text: 98.06%), "
              f"r_lo..r_hi={r022['r_lo']}..{r022['r_hi']} (text: 9)")
        assert abs(f1_022 - 0.001055) < 1e-6 and abs(f2_022 - 0.93248) < 1e-5
        assert abs(100 * pair_spin_022 - 0.113) < 0.001 and abs(100 * pair_tr5_022 - 98.06) < 0.01
        assert int(float(r022["r_lo"])) == 9 and int(float(r022["r_hi"])) == 9

        # Check 5x5 at h = 0.042
        r042 = [r for r in diag if abs(float(r["n"]) - 5.0) < 1e-9 and abs(float(r["h"]) - 0.042) < 1e-12][0]
        sep_by_r = {int(r["r"]): r for r in sep}
        L0 = float(sep_by_r[0]["share"])
        L5 = float(sep_by_r[5]["share"])
        L42 = float(sep_by_r[42]["share"])
        L43 = float(sep_by_r[43]["share"])
        # Connected corr at layer 43 divided by equal-plane value: f1 * exp(-43*E1) / L(43)
        corr43 = float(r042["f1"]) * math.exp(-43.0 * float(r042["E1"])) / L43
        print(f"    n=5, h=0.042: f1={100*L0:.2f}% (text: 7.44%), L(5)={L5:.5f} (text: 0.10090), "
              f"L(42)={L42:.5f} (text: 0.49357), L(43)={L43:.5f} (text: 0.50817), "
              f"C(43)/C(0)={corr43:.2e} (text: 2.2e-35)")
        assert abs(100 * L0 - 7.44) < 0.01 and abs(L5 - 0.10090) < 1e-5
        assert abs(L42 - 0.49357) < 1e-5 and abs(L43 - 0.50817) < 1e-5
        assert abs(corr43 - 2.2e-35) / 2.2e-35 < 0.05

        # Check smallest sampled 5x5 gap near h = 0.0433 (Fig. 5a ΔE = 0.03095)
        n5_rows = [r for r in diag if abs(float(r["n"]) - 5.0) < 1e-9]
        min_gap_row = min(n5_rows, key=lambda r: float(r["E2"]) - float(r["E1"]))
        min_gap = float(min_gap_row["E2"]) - float(min_gap_row["E1"])
        print(f"    n=5 min gap: h={min_gap_row['h']}, dE={min_gap:.5f} (Fig 5a: 0.03095), "
              f"r_lo..r_hi={min_gap_row['r_lo']}..{min_gap_row['r_hi']} (text: 3)")
        assert abs(min_gap - 0.03095) < 1e-5 and int(float(min_gap_row["r_hi"])) == 3

        # Check independent 5x5 diffs & h = 0.25 symmetry-excluded mode
        max_ind_diff = max(float(r["max_difference"]) for r in ind)
        max_ind_res = max(float(r["residual"]) for r in ind)
        max_sep_diff = max(float(r["difference"]) for r in ind_sep)
        r025_ind = [r for r in ind if abs(float(r["h"]) - 0.25) < 1e-12][0]
        r025_inv = [r for r in diag if abs(float(r["n"]) - 5.0) < 1e-9 and abs(float(r["h"]) - 0.25) < 1e-12][0]
        print(f"    Independent 5x5: max_diff={max_ind_diff:.2e} (<2e-13), max_res={max_ind_res:.2e} (<4.7e-13), "
              f"max_sep_diff={max_sep_diff:.2e} (<4e-15)")
        print(f"    n=5, h=0.25: E3_full={float(r025_ind['E3']):.5f} (text: 4.97389), "
              f"E3_inv={float(r025_inv['E3']):.5f} (text: 5.45825)")
        print(f"    n=5, h=0.25 symmetry mode 3: {[r for r in ind_sym if r['mode'] == '3']}")
        assert max_ind_diff < 2e-13 and max_ind_res < 4.7e-13 and max_sep_diff < 4e-15
        assert abs(float(r025_ind["E3"]) - 4.97389) < 1e-5 and abs(float(r025_inv["E3"]) - 5.45825) < 1e-5

        # Check sectors.csv 66 cases and pressure widths
        K_test = 0.5 * math.log(7.0 / 4.0)
        assert len(sec) == 66
        k_big = [r for r in sec if abs(float(r["K"]) - K_test) < 1e-6]
        assert len(k_big) == 33
        w_max = max(float(r["pressure_width"]) for r in k_big)
        w_min = min(float(r["pressure_width"]) for r in k_big)
        print(f"    sectors.csv (66 cases): K=0.2798 width range = [{w_min:.2e}, {w_max:.2e}] "
              f"(text: 5.08e-10 to 4.08e-2)")
        assert abs(w_max - 4.08e-2) / 4.08e-2 < 0.01 and abs(w_min - 5.08e-10) / 5.08e-10 < 0.01

        # Check number of sampled fields per layer size in diagnostics.csv (text: 251)
        counts_per_n = {n: sum(1 for r in diag if abs(float(r["n"]) - n) < 1e-9) for n in (3, 4, 5)}
        print(f"    diagnostics.csv counts per n: {counts_per_n} (text: 251 per layer size)")

        # Cross-check our independent 3x3 diagonalization against sectors.csv at e^{2h} = 5 (h = 0.5*log(5))!
        if HAS_NP:
            h_last = 0.5 * math.log(5.0)
            row_last = [r for r in k_big if abs(float(r["h"]) - h_last) < 1e-9][0]
            T, _, _ = build_3x3_transfer(K_test, h_last)
            evals_l = np.linalg.eigvalsh(T)[::-1]
            # Wait: check E1_00 against sectors.csv!
            # Get q=(0,0) spectrum
            Pq0 = np.zeros((512, 512), dtype=np.float64)
            for w, perm in R_perms.items():
                Pq0[perm, np.arange(512)] += 1.0 / 9.0
            wp, vp = np.linalg.eigh(Pq0)
            b0 = vp[:, wp > 0.5]
            ev0 = np.linalg.eigvalsh(b0.T @ T @ b0)[::-1]
            e1_ours = -math.log(ev0[1] / ev0[0])
            e2_ours = -math.log(ev0[2] / ev0[0])
            print(f"    Independent 3x3 vs sectors.csv (e2K=7/4, e2h=5): "
                  f"E1 diff = {abs(e1_ours - float(row_last['E100'])):.2e}, "
                  f"E2 diff = {abs(e2_ours - float(row_last['E200'])):.2e}")
            assert abs(e1_ours - float(row_last["E100"])) < 1e-12
            assert abs(e2_ours - float(row_last["E200"])) < 1e-12

        # Check Lanczos max residual across ALL rows of diagnostics.csv (text: < 7e-14)
        max_diag_res = max(float(r["residual"]) for r in diag)
        print(f"    diagnostics.csv max residual across all {len(diag)} rows: {max_diag_res:.2e} (text: < 7e-14)")
        assert max_diag_res < 7e-14

    print("PASS: All Proposition 5, Proposition 6, and Section 10 claims verified independently.")


if __name__ == "__main__":
    test_1_source_bundle_integrity()
    test_2_lemma3_zero_field()
    test_3_proposition4_directional()
    test_4_and_5_props56_and_sec10()
    print("\n" + "=" * 78)
    print("ALL ROUND 6 VERIFICATION TESTS PASSED!")
    print("=" * 78)
