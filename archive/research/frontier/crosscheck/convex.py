"""Check the first allowed Taylor coefficient for each rectangle of boxes.py."""
from functools import cache
from fractions import Fraction as Q
from pathlib import Path

def polygons(a,b):
    # A convex polyomino is uniquely a stack of nonempty rows, whose
    # adjacent intervals intersect, with each column appearing in a
    # contiguous interval of rows. The bounding width must be exact.
    width = (1 << (a - 1)) - 1
    intervals = [((1 << (j-i)) - 1) << i
                 for i in range(a-1) for j in range(i+1, a)]
    @cache
    def count(h, previous, seen):
        if h == b-1:
            return int(seen == width)
        return sum(count(h+1, row, row | seen) for row in intervals
                   if (h == 0 or row & previous)
                   and not (seen & ~previous & row))
    return count(0,0,0) if min(a,b) >= 2 else 0

def verify(path):
    for line in path.read_text().splitlines():
        name, *terms = line.split()
        if name[0].isdigit():
            a,b = map(int,name.split("x"))
            d = 2*(a+b-2)
            if d:
                c = polygons(a,b)
                assert Q(terms[d//2-1]) == -(d-2)*c
                print(f"{name}: {c} polygons with perimeter {d}")

if __name__ == '__main__':
    verify(Path(__file__).with_name('boxes12.txt'))
