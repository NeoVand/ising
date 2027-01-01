"""Round 2 independent numerical checks for the revised 58-page manuscript.

Run without creating bytecode outside this folder:
  PYTHONDONTWRITEBYTECODE=1 uv run --with numpy python3 -B "Anti Gravity/round2_checks.py" > "Anti Gravity/round2_checks.txt"
"""
import itertools
import math
import sys
from collections import defaultdict
from csv import DictReader
from decimal import Decimal as D, localcontext
from pathlib import Path
from statistics import mean, stdev

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent.parent
UNIFIED = ROOT / "unified"


def stats(vals):
    return mean(vals), stdev(vals) / math.sqrt(len(vals))


def section_1_shell_table():
    print("=== 1. EXACT PERIOD-SHELL MULTIPLICITY TABLE (3D CUBIC LATTICE) ===")

    def count_shell(vecs, cond):
        return sum(1 for v in vecs if cond(v))

    shells = {
        "Axial (+-1,0,0)": [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)],
        "Face-diag (+-1,+-1,0)": (
            [(s1, s2, 0) for s1 in (-1, 1) for s2 in (-1, 1)]
            + [(s1, 0, s2) for s1 in (-1, 1) for s2 in (-1, 1)]
            + [(0, s1, s2) for s1 in (-1, 1) for s2 in (-1, 1)]
        ),
        "Body-diag (+-1,+-1,+-1)": [
            (s1, s2, s3) for s1 in (-1, 1) for s2 in (-1, 1) for s3 in (-1, 1)
        ],
        "Double-axial (+-2,0,0)": [
            (2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2)
        ],
        "Knight (+-2,+-1,0)": sorted(
            {
                tuple(perm[i] * signs[i] for i in range(3))
                for perm in itertools.permutations([2, 1, 0])
                for signs in itertools.product((-1, 1), repeat=3)
            }
        ),
    }

    print(
        f"{'Shell':<26} {'p0':>4} {'p1':>5} {'p12':>5} {'p123':>5} "
        f"{'P_hat':>6} {'P_bar':>6} {'P_7cov':>7}"
    )
    for name, vecs in shells.items():
        c0 = len(vecs)
        c1 = sum(count_shell(vecs, lambda v, i=i: v[i] % 2 == 0) for i in range(3)) / 3
        c12 = (
            sum(
                count_shell(vecs, lambda v, i=i, j=j: (v[i] + v[j]) % 2 == 0)
                for i, j in [(0, 1), (0, 2), (1, 2)]
            )
            / 3
        )
        c123 = count_shell(vecs, lambda v: sum(v) % 2 == 0)
        phat = 3 * c1 - 2 * c0
        pbar = (phat + c123) / 2
        p7 = (3 * c1 + 3 * c12 + c123 - 3 * c0) / 4
        print(f"{name:<26} {c0:4.0f} {c1:5.1f} {c12:5.1f} {c123:5.0f} {phat:6.1f} {pbar:6.1f} {p7:7.2f}")


def enum_3d_cover(n, seams):
    m = n ** 3
    V = m if seams is None else 2 * m
    edges = []
    for v in range(V):
        sh = v // m
        r = v % m
        x, y, z = r % n, (r // n) % n, r // (n * n)
        for ax, (dx, dy, dz) in enumerate([(1, 0, 0), (0, 1, 0), (0, 0, 1)]):
            nx, ny, nz = x + dx, y + dy, z + dz
            wrap = (nx == n) or (ny == n) or (nz == n)
            nx, ny, nz = nx % n, ny % n, nz % n
            nsh = sh ^ (1 if (wrap and seams is not None and ax in seams) else 0)
            w = nsh * m + nx + n * ny + n * n * nz
            edges.append((v, w))
    hist = defaultdict(int)
    for mask in range(1 << V):
        k = mask.bit_count()
        b = sum(((mask >> u) ^ (mask >> w)) & 1 for u, w in edges)
        hist[(k, b)] += 1
    return V, hist


def section_2_exact_n2_7cov():
    print("\n=== 2. EXACT 3D ENUMERATION AT n=2: ALL 4 INDEX-1/2 COVERS & P_7cov ===")
    h0 = enum_3d_cover(2, None)
    h1 = enum_3d_cover(2, {2})
    h12 = enum_3d_cover(2, {0, 1})
    h123 = enum_3d_cover(2, {0, 1, 2})

    G = {
        int(i): D(t)
        for i, t in (l.split() for l in (UNIFIED / "G34.txt").read_text().splitlines())
    }
    K = D("0.221654626")

    with localcontext() as ctx:
        ctx.prec = 60
        w = (-2 * K).exp()

        def fug_coeffs(Vh, maxj=6):
            V, H = Vh
            z = [D(0)] * (V + 1)
            for (k, b), cnt in H.items():
                z[k] += cnt * (w ** b)
            logz = {}
            for j in range(1, maxj + 1):
                logz[j] = (j * z[j] - sum(i * logz[i] * z[j - i] for i in range(1, j))) / j
            return {j: logz[j] / V + G[j] / j for j in range(1, maxj + 1)}

        f0, f1, f12, f123 = [fug_coeffs(h) for h in (h0, h1, h12, h123)]
        print("Fugacity excess [q^j](p - P) at n=2, K=0.221654626:")
        print(
            f"{'j':>2} {'p0-P':>14} {'p1-P':>14} {'p12-P':>14} {'p123-P':>14} "
            f"{'P_hat-P':>14} {'P_bar-P':>14} {'P_7cov-P':>14}"
        )
        for j in range(1, 7):
            phat = 3 * f1[j] - 2 * f0[j]
            pbar = (phat + f123[j]) / 2
            p7 = (3 * f1[j] + 3 * f12[j] + f123[j] - 3 * f0[j]) / 4
            print(
                f"{j:2d} {f0[j]:+14.5E} {f1[j]:+14.5E} {f12[j]:+14.5E} {f123[j]:+14.5E} "
                f"{phat:+14.5E} {pbar:+14.5E} {p7:+14.5E}"
            )

        print("\nExact pressures minus P34 at n=2, K=0.221654626:")
        print(f"{'h':>4} {'p0-P':>12} {'P_hat-P':>12} {'p123-P':>12} {'P_bar-P':>12} {'P_7cov-P':>12}")

        def eval_p(Vh, q):
            V, H = Vh
            s = sum(cnt * (w ** b) * (q ** k) for (k, b), cnt in H.items())
            return 3 * K - q.ln() / 2 + s.ln() / V

        for hs in ["0.10", "0.25", "0.50", "1.00", "2.00"]:
            h = D(hs)
            q = (-2 * h).exp()
            P = 3 * K + h - sum(G[j] * (q ** j) / j for j in G)
            p0, p1, p12, p123 = [eval_p(x, q) for x in (h0, h1, h12, h123)]
            phat = 3 * p1 - 2 * p0
            pbar = (phat + p123) / 2
            p7 = (3 * p1 + 3 * p12 + p123 - 3 * p0) / 4
            print(
                f"{hs:>4} {p0-P:+12.4E} {phat-P:+12.4E} {p123-P:+12.4E} "
                f"{pbar-P:+12.4E} {p7-P:+12.4E}"
            )


def section_3_bouquet_n3():
    import numpy as np

    print("\n=== 3. VERIFICATION OF EQ. (31) BOUQUET COEFFICIENT AT n=3 ===")
    K = 0.221654626
    L = 3
    n_sites = L * L
    size = 1 << n_sites
    states = np.arange(size, dtype=np.uint32)
    bits = (states[:, None] >> np.arange(n_sites)) & 1
    count = bits.sum(axis=1)
    grid = np.arange(n_sites).reshape(L, L)
    sx = (bits @ (1 << np.roll(grid, 1, 0).ravel())).astype(np.uint32)
    sy = (bits @ (1 << np.roll(grid, 1, 1).ravel())).astype(np.uint32)
    e_in = 2 * n_sites - 2 * (count[states ^ sx] + count[states ^ sy])
    vert = np.exp(K * (n_sites - 2 * count[states[:, None] ^ states]))

    G = {
        int(i): float(t)
        for i, t in (l.split() for l in (UNIFIED / "G34.txt").read_text().splitlines())
    }
    a0 = math.exp(-12 * K)
    u = math.exp(4 * K) - 1
    pred_coeff = -3 * (a0 ** 5) * (u ** 6)
    print(f"Predicted Eq.(31) leading coeff -3 a0^5 u^6 = {pred_coeff:.10e}")
    for h in [1.0, 1.5, 2.0]:
        q = math.exp(-2 * h)
        diag = np.exp(0.5 * K * e_in + 0.5 * h * (n_sites - 2 * count))
        T = diag[:, None] * vert * diag[None, :]
        lam = np.linalg.eigvalsh(T)
        p3 = math.log(float(np.sum(lam ** 3))) / 27.0
        p336 = math.log(float(np.sum(lam ** 6))) / 54.0
        phat = 3 * p336 - 2 * p3
        P = 3 * K + h - sum(G[j] * (q ** j) / j for j in range(1, 35))
        diff = phat - P
        ratio = diff / (pred_coeff * q ** 5)
        print(
            f"h={h:.1f}: P_hat - P = {diff:+.6e}, predicted = {pred_coeff*q**5:+.6e}, "
            f"ratio = {ratio:.6f}"
        )


def section_4_joint_estimators():
    print("\n=== 4. PAIRED SINGLE-CUBE ESTIMATORS ON unified/joint.csv (h=0.10) ===")
    pressures = {
        int(r.split()[0]): float(r.split()[2])
        for r in (UNIFIED / "cylinder.txt").read_text().splitlines()[1:]
        if r.split()[1] == "0.10"
    }
    transfer = {
        int(l.split()[0]): list(map(float, l.split()[1:]))
        for l in (UNIFIED / "transfer.txt").read_text().splitlines()
    }
    chains = defaultdict(lambda: defaultdict(lambda: [0] * 6))
    with (UNIFIED / "joint.csv").open() as f:
        for row in DictReader(f):
            n = int(row["n"])
            c = int(row["chain"])
            b = chains[n][c]
            b[0] += int(row["steps"])
            b[1] += int(row["any"])
            b[2] += int(row["xor_xyz"])
            b[3] += int(row["x"]) + int(row["y"]) + int(row["z"])
            b[4] += int(row["xor_xy"]) + int(row["xor_xz"]) + int(row["xor_yz"])
            b[5] += int(row["both_xy"]) + int(row["both_xz"]) + int(row["both_yz"])

    print("P34 = 0.84308582 (Arb 34-moment enclosure: [0.84306568, 0.84310522])")
    for n in [3, 4, 5]:
        pc = pressures[n]
        vc, vp, vpp = [], [], []
        for c, (N, u, xyz, s1, s12, pairs) in sorted(chains[n].items()):
            vc.append(pc - u / (3 * N * n ** 3))
            vp.append(pc - (u + xyz) / (6 * N * n ** 3))
            vpp.append(pc - (3 * u - s1) / (6 * N * n ** 3))
        mc, sc = stats(vc)
        mp, sp = stats(vp)
        mpp, spp = stats(vpp)
        print(
            f"n={n}: P_count={mc:.8f}({sc:.2e})  P_+={mp:.8f}({sp:.2e})  "
            f"naive P_++={mpp:.8f}({spp:.2e})"
        )
    print("\nPure face-diagonal share of pair hits (any - xor_xyz) / pair_hits:")
    for n in [3, 4, 5, 6, 7]:
        miss = sum(v[1] - v[2] for v in chains[n].values())
        pairs = sum(v[5] for v in chains[n].values())
        print(f"n={n}: missed(any-xyz) = {miss:5d}, pair_hits = {pairs:6d}, ratio = {miss/pairs:.4f}")

    print("\n7-cover P_7cov vs P_bar from joint.csv at n=3,4:")
    for n in [3, 4]:
        _, _, pcube = transfer[n]
        v7, vb = [], []
        for c, (N, u, xyz, s1, s12, pairs) in sorted(chains[n].items()):
            w1 = -0.5 * math.log(1 - s1 / (3 * N))
            w12 = -0.5 * math.log(1 - s12 / (3 * N))
            w123 = -0.5 * math.log(1 - xyz / N)
            vb.append(pcube - (3 * w1 + w123) / (2 * n ** 3))
            v7.append(pcube - (3 * w1 + 3 * w12 + w123) / (4 * n ** 3))
        mb, sb = stats(vb)
        m7, s7 = stats(v7)
        print(f"n={n}: P_bar={mb:.8f}({sb:.2e})  P_7cov={m7:.8f}({s7:.2e})")


if __name__ == "__main__":
    section_1_shell_table()
    section_2_exact_n2_7cov()
    section_3_bouquet_n3()
    section_4_joint_estimators()
