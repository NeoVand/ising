"""Exhaust the internal cutting and sewing operations in geometry/README.md.

Four levels with three sites each. The transverse rows on levels 0 and 3
are paths, the middle levels have no transverse bonds. All vertical bonds
are present, with periodic height. A state is a pair of bit masks (positive,
odd), with odd a subset of positive. Test connected supports only.

At exp(2K) = 2 the three edge weights are 1, 1/4, 3/4. Use exact integer
arithmetic. This test makes no claim about bulk or exterior estimates.
"""
from collections import Counter

edges = [(0,1), (1,2), (9,10), (10,11)] + [(j, (j+3) % 12) for j in range(12)]
pairs = [(1 << i) | (1 << j) for i, j in edges]
last, middle = 7 << 13, 7 << 7
cuts = last | middle
adj = [sum(1 << k for k, e in enumerate(edges) if i in e) for i in range(12)]


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def boundary(es):
    result = 0
    for k in bits(es):
        result ^= pairs[k]
    return result


def vertices(es):
    result = 0
    for k in bits(es):
        result |= pairs[k]
    return result


def pieces(sites, es):
    while sites:
        new = sites & -sites
        seen = 0
        while new:
            seen |= new
            nxt = 0
            for i in bits(new):
                nxt |= vertices(adj[i] & es)
            new = nxt & ~seen
        yield seen
        sites ^= seen


def states():
    for odd in range(1 << 16):
        if (odd & last).bit_count() % 2 == 0 or boundary(odd):
            continue
        available = ((1 << 16)-1) ^ odd
        even = available
        while True:
            yield even | odd, odd
            if not even:
                break
            even = (even - 1) & available


def weight(occ, odd):
    # Multiply by 4^|E|. For several disjoint components this factor is
    # applied once, including all the zero edges.
    return 3**odd.bit_count() * 4**(16 - occ.bit_count())


def test():
    counts = Counter()
    side = [7 << (3*h) for h in range(4)]
    for occ, odd in states():
        d = vertices(occ)
        if next(pieces(d, occ)) != d:
            continue
        counts['connected'] += 1
        assert all(((7 << (4+3*h)) & odd).bit_count() % 2 for h in range(4))
        parts = list(pieces(d, occ & ~cuts))
        ports = vertices(occ & cuts)
        assert all(p & ports for p in parts)
        sources = boundary(odd & cuts)
        assert boundary(odd & ~cuts) == sources
        assert all((p & sources).bit_count() % 2 == 0 for p in parts)
        cross = []
        for h in (0, 2):
            through = [p for p in parts if (p & sources & side[h]).bit_count() % 2]
            assert through and all((p & sources & side[h+1]).bit_count() % 2 for p in through)
            cross.append(len(through))
        counts['multiple_crossings'] += int(max(cross) > 1)
        counts['extra_pieces'] += int(len(parts) > 2)
        cut_product = (1 << len(parts)) * weight(occ & ~cuts, odd & ~cuts)
        seam_num = 3**(odd & cuts).bit_count()
        seam_den = 4**(occ & cuts).bit_count()
        # Recover the uncut internal weight, including 2^(1-number of pieces).
        assert (weight(occ, odd) << len(parts)) * seam_den == cut_product * seam_num
        # Retain only the upper seam and connect each face by a path.
        columns = [k - 13 for k in bits(occ & last)]
        mark = columns[0]
        desired = (1 << mark) | (1 << (9+mark))
        correction = boundary(odd & last) ^ desired
        tree = toggle = 0
        for h in (0, 3):
            for j in range(mark, columns[-1]):
                k = (0 if h == 0 else 2) + j
                tree |= 1 << k
                if correction & (1 << (3*h + j)):
                    toggle |= 1 << k
                    correction ^= pairs[k]
        assert not correction
        sew = (occ & ~last) | tree
        new_odd = (odd & ~last) ^ toggle
        new_d = vertices(sew)
        assert not (new_odd & ~sew)
        assert boundary(new_odd) == desired
        assert not (d & ~new_d)
        assert next(pieces(new_d, sew)) == new_d
        assert (new_d ^ d).bit_count() <= tree.bit_count()
        counts['new_vertices'] += int(d != new_d)
        counts['three_odd_ports'] += int((odd & last).bit_count() == 3)
        counts['multiple_open_components'] += int(next(pieces(d, occ & ~last)) != d)
        counts['tree_changes_existing_parity'] += int(bool(toggle & occ))
        factor = 4**((occ & last).bit_count() + tree.bit_count()) * 2**tree.bit_count()
        assert weight(occ, odd) * 2**new_d.bit_count() <= factor * weight(sew, new_odd) * 2**d.bit_count()
        assert (sew & ~tree) | (occ & (tree | last)) == occ
        assert (new_odd & ~tree) | (odd & (tree | last)) == odd
    for key, value in sorted(counts.items()):
        assert value > 0
        print(key, value)


if __name__ == '__main__':
    test()
