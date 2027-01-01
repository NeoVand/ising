"""Compare the pressure predictions on two critical square lattices and a chain.
All prediction parameters are determined before applying the pressure benchmark.
"""
from decimal import Decimal as D,localcontext
from square import isotropic_p
from pathlib import Path
from pressure import fejer, read_rows, DATA, moments
from anisotropic import pressure as anisotropic_p

OUT = Path(__file__).resolve().parents[1]/"prl"


def estimates(g,c):
    d = fejer(g)
    W = c+D("0.75")
    for n in range(2,len(d)):
        W -= d[n]/((n-1)*n*(n+1))
        X = D(4)*sum((n-j)*d[j] for j in range(1,n))/n**2
        T = W - d[n]/n * (D(1)/(2*n)+D(1)/(2*(n+1)))
        raw_index = 4*(n-1)*sum(d[:n+1])/(n*n*X)-1
        r = max(D(1),min(D(2),raw_index))
        A = r*(1+r)/(4*(3-r))
        basic = W-A*X/n**2
        fit = W-A*(1-(r-1)/(2*n+2))*X/(n*n-1)
        assert X/32 <= (W-fit)*n**2 <= 8*X
        yield n, W,T,basic,fit,2-r,X


def chain_g(k,m):
    # M(t)=(1-t)/sqrt(1-2*x*t+t^2), so 2G_j=P_j(x)-P_{j-1}(x).
    x = 1-2*(-4*k).exp()
    p = [D(1),x]
    for j in range(1,m):
        p.append(((2*j+1)*x*p[-1]-j*p[-2])/(j+1))
    return [D(1)]+[(p[j]-p[j-1])/2 for j in range(1,len(p))]


def test(name,g,c,p):
    print(name, "pressure",f"{p:.18f}")
    with (OUT/(name+".dat")).open("w") as f:
        print("n Werr Terr basicerr Aerr exponent ratio improvement",file=f)
        for n,W,T,basic,A,alpha,X in estimates(g,c):
            e = W-p
            assert X/(32*n*n) <= e <= 8*X/(n*n)
            row = [abs(e),abs(T-p),abs(basic-p),abs(A-p),alpha,n*n*e/X,e/abs(A-p)]
            text = str(n)+" "+" ".join(f"{v:.12e}" for v in row)
            print(text,file=f)
            if n in (4,8,16,32):
                print(text)


def main():
    with localcontext() as ctx:
        ctx.prec=180
        u = [D(a)-D(b)*D(2).sqrt() for _,a,b in
             (l.split() for l in (OUT/"square-moments.txt").read_text().splitlines())]
        a = [D(x)/D(36)**int(j) for j,x in
             (l.split() for l in (OUT/"anisotropic-moments.txt").read_text().splitlines())]
        assert len(u)==len(a)==32 and u[0]==a[0]==1
        ctx.prec=80
        test("isotropic",u,(1+D(2).sqrt()).ln(),isotropic_p())
        test("anisotropic",a,D(6).ln()/2,anisotropic_p())
        for k in ("0.3","1.5","2.5"):
            K = D(k)
            test("chain"+k,chain_g(K,63),K,(K.exp()+(-K).exp()).ln())
        K = D("0.221654626")
        g = moments(read_rows(DATA),(-4*K).exp())
        with (OUT/"cubic.dat").open("w") as f:
            print("n W T basic A exponent X", file=f)
            for n,*row in estimates(g,3*K):
                print(n,*(f"{x:.15f}" for x in row),file=f)


if __name__ == "__main__":
    main()
