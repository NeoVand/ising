"""Replay the finite checks with the Python standard library and archived data.

Opus supplied the chain summaries and iterative spectra. This independent
reduction uses exact rational high-temperature coefficients, unrounded G34,
the unified cylinder calculation, and direct sector spectra through n = 4.
See README.md for provenance and instructions for regenerating the inputs.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import acosh, fsum, log, sqrt
from pathlib import Path
from statistics import variance

HERE = Path(__file__).resolve().parent
K0 = D("0.221654626")
FIELD = D("0.5")
# [tanh(K)^(2j)], j=1,...,23, pressure - log(2) - 3 log cosh K.
# H. Arisue and T. Fujiwara, Table I, https://arxiv.org/pdf/hep-lat/0209002#page=3
HOT = tuple(map(Fraction, (
    "0", "3", "22", "375/2", "1980", "24044", "319170", "18059031/4",
    "201010408/3", "5162283633/5", "16397040750", "266958797382",
    "4437596650548", "525549581866326/7", "6448284363491202/5",
    "179577198475709847/8", "395251648062268272", "21093662188820520521/3",
    "126225408651399082182", "4569217533196761997785/2",
    "291591287110968623857940/7", "8410722262379235048686604/11",
    "14120314204713719766888210",
)))


def pressure_46(k):
    c, s = (k.exp()+(-k).exp())/2, (k.exp()-(-k).exp())/2
    v = s/c
    terms = [v**(2*j)*a.numerator/a.denominator for j,a in enumerate(HOT,1)]
    assert len(terms) == 23
    return D(2).ln()+3*c.ln()+sum(terms),terms[-1]


def pressure_34(h):
    g = {int(i): D(x) for i,x in (line.split() for line in
         (HERE.parent/"G34.txt").read_text().splitlines())}
    assert list(g) == list(range(1,35))
    q = (-2*h).exp()
    return 3*K0+h-sum(x*q**j/j for j,x in g.items()), q**35/(35*(1-q))


def read_spectra():
    traces, dense, it, cyl = {}, {}, {}, {}
    for line in (HERE/"spectra.txt").read_text().splitlines():
        k,h,n,kind,a,b,x = line.split()
        p = D(k),D(h),int(n)
        if kind == "trace":
            traces[p] = D(a),D(b),D(x)
        else:
            assert kind == "gap"
            dense[p,int(a),int(b)] = D(x)
    # Original unmodified band data. Its cylinder pressures are less accurate
    # at n=5 than those obtained using the block sums in ../cylinder.cpp.
    for file in ["band.txt","band_h0.txt"]:
        for line in (HERE/file).read_text().splitlines():
            fields = line.split()
            k = D(fields.pop(0)) if file == "band_h0.txt" else K0
            n,h,kind,*rest = fields
            if kind == "cyl":
                continue
            b,gap,res = rest
            key = ((k,D(h),int(n)),int(kind),int(b))
            assert key not in it and D(res)<D("4e-5")
            it[key] = D(gap)
    for line in (HERE.parent/"cylinder.txt").read_text().splitlines()[1:]:
        n,h,x,gap,*_ = line.split()
        p = K0,D(h),int(n)
        cyl[p] = D(x)
        assert abs(it[p,0,0]-D(gap))<D("2e-8")
    assert len(traces)==12 and len(dense)==48
    diffs = [abs(x-it[key]) for key,x in dense.items()]
    assert max(diffs)<D("1e-8")
    print("Dense sector gaps checked against the supplied power iterations:",len(diffs))
    print(f"Largest absolute difference: {max(diffs):.3E}")
    return traces,dense,it,cyl


def first_band(gaps,p):
    n = p[-1]
    # Count all grid momenta once, unfolding reflection and exchange orbits.
    def pair(a,b):
        return sorted((min(a,n-a),min(b,n-b)))
    w = [gaps[(p,*pair(a,b))] for a in range(n) for b in range(n)]
    return sum((-n*x).exp() for x in w)


def pressures():
    traces,dense,it,cyl = read_spectra()
    print("h=0: high-temperature series through v^46, v=tanh(K).")
    print("K     reference         last term (not a remainder bound)")
    for k in map(D,("0.08","0.11","0.14")):
        p,term = pressure_46(k)
        print(f"{k}  {p:.14f}  {term:.4E}")
    ref,tail = pressure_34(FIELD)
    print(f"K={K0} h={FIELD}: P34={ref:.24f}  tail <= {tail:.4E} assuming the rows")
    print("Cube, cylinder, corrected and band errors versus these references.")
    print("r=(p_cube-p_long)/(p_cube-reference). B/U is the leading fraction of the excited trace.")
    print("K           h    n     cube           cylinder        corrected       band           r          B/U")
    test = {}
    for key in sorted(traces)+[(K0,FIELD,5)]:
        k,h,n = key
        r = ref if h else pressure_46(k)[0]
        if key in traces:
            pc,u,z = traces[key]
            if h:
                assert abs(cyl[key]-pc)<D("1e-12")
                pc = cyl[key]
            b = first_band(dense,key)
            assert abs(b-first_band(it,key)) < D("1e-8")*b
            assert 0<b<=u
            e = pc-r
            cube = e+(1+u).ln()/n**3
            long = e+(1+z).ln()/(2*n**3)
            corr = 3*long-2*cube
            share = (cube-long)/cube
            test[key] = cube,long,corr,share,b/u
            print(f"{k:<11} {h:<4} {n}  {cube:+.5E}    {e:+.5E}    {corr:+.5E}    "
                  f"{e-2*b/n**3:+.5E}    {share:.6f}   {b/u:.7f}")
        else:
            e = cyl[key]-r
            est = e-2*first_band(it,key)/n**3
            print(f"{k:<11} {h:<4} {n}       --          {e:+.5E}          --          {est:+.5E}        --         --")
            print(f"n=5 ratio of cylinder to absolute band error: {e/abs(est):.1f} (floating-point comparison)")
    for row in (HERE/"zero_field.txt").read_text().splitlines()[1:]:
        k,n,a,b,c,f,*_ = row.split()
        vals = test[D(k),D(0),int(n)]
        for x,y in zip(vals,(a,b,c,f)):
            assert abs(x-D(y))<=max(abs(x)*D("6e-5"),D("2e-14"))
    for row in (HERE/"zero_band.txt").read_text().splitlines():
        k,n,_,frac,_ = [v.split("=")[1] for v in row.split()]
        assert abs(test[D(k),D(0),int(n)][-1]-D(frac))<=D("5.1e-6")
    print("Recorded zero-field pressures and sector fractions checked at the precision of the stored reports.")


def effective_masses():
    data = sorted(tuple(map(float,line.split())) for line in
                  (HERE/"mass_h010_L12.txt").read_text().splitlines())
    n,L = len(data),12
    assert n==40 and [u[0] for u in data]==list(range(n)) and all(len(u)==9 for u in data)
    def reduce(rows):
        # Each chain subtracts its own mean squared in the supplied file.
        # Reconstruct the cross-chain estimate by adding L^2 times the
        # unbiased sample variance of chain-mean magnetizations per site.
        delta = L**2*variance(row[-1] for row in rows)
        raw = [fsum(u[j] for u in rows)/len(rows) for j in range(1,8)]
        c = [x+delta for x in raw]
        return ([log(raw[j]/raw[j+1]) for j in range(5)] +
                [log(c[j]/c[j+1]) for j in range(5)] +
                [acosh((c[j]+c[j+2])/(2*c[j+1])) for j in range(5)])
    full = reduce(data)
    leave = [reduce(data[:j]+data[j+1:]) for j in range(n)]
    # Delete-one jackknife across whole chains. Slopes share separations.
    err = [(n-1)/sqrt(n)*sqrt(variance(col)) for col in zip(*leave)]
    print("12^3 layer correlations, K=.221654626 h=.10, 40 chains. Parentheses in the paper give jackknife SE.")
    print("k  raw log      SE          cross log    SE          cosh(k+1)    SE")
    old = (HERE/"mass_fit.txt").read_text().splitlines()[-5:]
    for k in range(5):
        assert abs(full[k]-float(old[k].split()[1].split("=")[1]))<5.1e-5
        assert abs(err[k]-float(old[k].split()[3]))<5.1e-5
        print(k," ".join(f"{full[j]:.8f}  {err[j]:.8f}" for j in (k,5+k,10+k)))
    print("The raw column matches the Opus output. The cross log uses the cross-chain disconnected product.")
    print("The cosh estimator uses C(k), C(k+1) and C(k+2). It handles one periodic cosh exactly.")
    print("These are finite-volume effective masses. No error for higher states or finite size is included.")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 80
        pressures()
    effective_masses()
