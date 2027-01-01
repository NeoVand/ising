"""Binary64 values exp(-j/100) checked by integer Taylor bounds."""
from math import factorial
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q


def output():
    # A positive-expansion truncation of exp(x) gives a lower bound,
    # with geometric majorant of all terms from degree 101 onwards (x <= 15).
    d = factorial(100) * 100**100
    for j in range(1501):
        s = 1
        for k in range(100, 0, -1):
            # Horner evaluating sum_{m=0}^100 (j/100)^m/m!.
            if k == 100:
                a = 1
            a *= 100*k
            s = j*s + a
        assert a == d
        lo,hi = Q(s,d), Q(s,d)+Q(2*j**101,d*10100)
        # lo <= exp(j/100) <= hi. Verify relative error of exp(-j/100).
        val = float((-D(j)/100).exp())
        delta = Q(101,100*2**53)
        assert 1-delta <= lo*Q(val) <= hi*Q(val) <= 1+delta
        assert 2**-22 < val <= 1
        print(val.hex())


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec = 80
        output()
