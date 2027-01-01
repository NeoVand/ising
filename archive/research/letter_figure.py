"""Reproduce the two panels of the Letter from the pinned cubic-lattice moments."""
from decimal import Decimal as D, localcontext
from pathlib import Path
from pressure import DATA, read_rows, moments, fejer

OUT = Path(__file__).resolve().parents[1]/"prl"


def main():
    rows = read_rows(DATA)
    with localcontext() as ctx:
        ctx.prec = 100
        d = [fejer(moments(rows,(-4*D(k)).exp()))
             for k in ("0.1","0.221654626","0.30")]
        with (OUT/"response.dat").open("w") as f:
            print("n hot transition cold",file=f)
            for n in range(2,37):
                vals = [4 * sum((n-j)*a[j] for j in range(1,n))/n**2 for a in d]
                print(n, *(f"{val:.13f}" for val in vals), file=f)
        with (OUT/"widths.dat").open("w") as f:
            print("h folded geometric",file=f)
            for j in range(121):
                h = D(j)/500
                folded = (2/(h.exp()+(-h).exp()))**70 / D(34).sqrt()
                geometric = 2/(35*(1+(70*h).exp()))
                print(f"{h:.3f} {folded:.12e} {geometric:.12e}", file=f)


if __name__ == "__main__":
    main()
