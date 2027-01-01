# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath>=1.3,<2"]
# ///
"""A synthetic control for the three-moment estimator. No Ising data.

Run: uv run winding/moment_control.py

The symmetric variable has total mass 3/4 at |X|=1, and 2^(-j)/4
at |X|=1-j^(-2), j>=1. Thus M(t)=E exp(tX) and
E(t) = log M(t) - t + log(8/3). Minimizing j log 2 + t/j^2
gives the stretched-exponential rate m=3(log(2)/2)^(2/3).

An extra diagnostic comes from the saddle j*=(2t/log(2))^(1/3).
In the sum for E(t), Laplace expansion predicts the multiplier C0*t^(1/6)
of exp(-m*t^(1/3)), with C0=sqrt(2*pi*(2/log(2))^(1/3)/(3*log(2)))/3.
In the moments, t*log(1-j^-2) instead of -t/j^2 costs t/(2*j*^4)
to leading order, i.e. the ratios should approach 1 from below with
gap ~ C1*t^(-1/3), C1=(log(2)/2)^(4/3)/2. These diagnostics are specific
to the synthetic model. They do not enter any of the root estimates.
"""
from mpmath import mp

SIZES = (10, 100, 1_000, 10_000, 100_000, 1_000_000)
RUNS = ((200, 700), (245, 900))  # decimal digits, series cutoff


def inputs(n, cutoff):
    """Return log a_k at k=n,2n,4n,8n, and the independent real-axis E(2n)."""
    t = 2*n
    moments = [mp.mpf(3)/4 for _ in range(4)]
    extra = mp.exp(-2*t)
    for j in range(1, cutoff+1):
        w = mp.ldexp(mp.one, -j)
        u = mp.one/(j*j)
        power = (1-u)**t
        for i in range(4):
            moments[i] += (w/4)*power
            power *= power
        # Compute from the Laplace transform, not from the moment coefficients.
        extra += (w/3)*(mp.exp(-t*u) + mp.exp(-t*(2-u)))
    logs = [mp.log(x)-mp.loggamma(1+(t<<i)) for i,x in enumerate(moments)]
    # Each omitted moment is <= 2^-cutoff / 4, and each moment >= 3/4.
    # Thus the errors in log a_k and E(t) are <= 2^-cutoff/3 and
    # 2*2^-cutoff/3 respectively, before floating-point rounding.
    bound = mp.ldexp(mp.mpf(2)/3, -cutoff)
    assert bound < mp.power(10, -mp.dps)
    assert bound < extra * mp.mpf('1e-60')
    return logs, mp.log1p(extra)


def estimate(n, logs, initial):
    def F(d):
        return [v+mp.loggamma(1+(n<<i)*d) for i,v in enumerate(logs)]

    def equation(d):
        a,b,c = F(d)
        return c-3*b+2*a

    # With x=nd, the derivative divided by 2n is the positive sum
    # sum_{k>=1} 3kx / ((k+x)(k+2x)(k+4x)), by the digamma series.
    lo,hi = mp.one,mp.mpf('2.1')
    assert equation(lo) < 0 < equation(hi)
    d = mp.mpf(initial)
    for _ in range(32):
        residual = equation(d)
        if abs(residual) < mp.power(10, 16-mp.dps):
            break
        if residual > 0:
            hi = d
        else:
            lo = d
        slope = n * sum(k*mp.digamma(1+j*n*d)
                        for k,j in ((4,4),(-6,2),(2,1)))
        assert slope > 0
        candidate = d-residual/slope
        d = candidate if lo < candidate < hi else (lo+hi)/2
    else:
        raise ArithmeticError('Root did not converge')
    assert 1 < d < mp.mpf('2.1')
    a,b,_ = F(d)
    return d, mp.log(d)+b-2*a, mp.exp((b-a)/(n*d))


def control(n, digits, cutoff, initial):
    with mp.workdps(digits):
        logs,E = inputs(n, cutoff)
        d,A,B = estimate(n, logs[:3], initial)
        d2,_,_ = estimate(2*n, logs[1:], initial)
        drift = n*mp.log(2)*(d2-d)
        assert 1 < d < d2 < 2 and 0 < drift < 1 and E > 0
        mass = -mp.log(drift)*mp.root(B/(n*d), 3)
        return (E, 2-d, 2-d2, abs(1-B), drift/E,
                (mp.log(mp.mpf(8)/3)-A)/(4*E), mass)


def main():
    mp.dps = 60
    target = 3*mp.root(mp.log(2)/2, 3)**2
    print('Synthetic symmetric endpoint distribution only. No Ising data.')
    print('alpha = 1, kappa = 1/3, d = 2, B = 1, A = log(8/3)')
    print('m = 3(log(2)/2)^(2/3) =', mp.nstr(target, 15))
    print('R_d = n log(2) (d_2n - d_n)/E(2n),  R_A = (A - A_n)/(4 E(2n))')
    print('m_n = -log[n log(2) (d_2n - d_n)] (B_n/(n d_n))^(1/3)')
    print()
    print(f"{'n':>9} {'E(2n)':>12} {'2-d_n':>12} {'|1-B_n|':>12}"
          f" {'R_d':>13} {'R_A':>13} {'m_n':>12} {'m_n/m':>10}")
    worst = mp.zero
    for n in SIZES:
        first = control(n, *RUNS[0], '2')
        second = control(n, *RUNS[1], '1.95')
        worst = max(worst, max(abs((a-b)/b) for a,b in zip(first, second)))
        E, gap, _, err_B, rd, ra, mass = second
        print(f"{n:9,d} {float(E):12.5e} {float(gap):12.5e} {float(err_B):12.5e}"
              f" {float(rd):13.10f} {float(ra):13.10f} {float(mass):12.9f}"
              f" {float(mass/target):10.7f}")
    assert worst < mp.mpf('1e-45')
    # Test the last row against the predicted finite-n bias, not just unity.
    t = 2*SIZES[-1]
    c0 = mp.sqrt(2*mp.pi*mp.root(2/mp.log(2),3)/(3*mp.log(2)))/3
    c1 = mp.root(mp.log(2)/2,3)**4/2
    gap_scale = c1/mp.root(t,3)
    assert all(abs((1-r)/gap_scale-1) < mp.mpf('0.02') for r in (rd,ra))
    bias = (mp.log(c0)+mp.log(t)/6)/mp.root(t,3)
    assert abs((target-mass)/bias-1) < mp.mpf('0.01')
    assert abs(mass/target-1) < mp.mpf('0.02')
    print()
    print('Largest n, synthetic saddle diagnostic (not used in the estimators)')
    print('Predicted gap 1-R ~',mp.nstr(gap_scale,7),
          '  observed 1-R_d =',mp.nstr(1-rd,7), '  1-R_A =',mp.nstr(1-ra,7))
    print('Predicted m-m_n ~',mp.nstr(bias,7),'  observed =',mp.nstr(target-mass,7))
    print()
    print('Checks: 200 digits/700 terms vs 245 digits/900 terms, independent root starts.')
    print('Maximum relative discrepancy (including 2-d_2n):', mp.nstr(worst, 4))
    print('Each omitted log-series tail is bounded by (2/3) 2^(-cutoff).')


if __name__=='__main__':
    main()
