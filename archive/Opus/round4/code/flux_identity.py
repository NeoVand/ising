"""Exact test of the identity behind the cyclic-renewal proof (tex/cyclic_renewal.tex), field allowed:
   Z(two-sheet cover)/Z^2 = Pr{ every component of n1+n2 not joined to the ghost carries even total current through the seam },
n1,n2 independent sourceless currents. Enumerates 3 states per edge and current (0, even>0, odd). Graphs: ring of 3, and a 2x3 strip ring."""
import itertools, math
def test(V,E,seam,K,h):
    # spin sums
    def Z(V,E):
        t=0
        for s in itertools.product((1,-1),repeat=V): t+=math.exp(K*sum(s[a]*s[b] for a,b in E)+h*sum(s))
        return t
    cover=[(a,b+V*(i in seam)) for i,(a,b) in enumerate(E)]+[(a+V,(b+V*(1-(i in seam)))) for i,(a,b) in enumerate(E)]
    lhs=Z(2*V,cover)/Z(V,E)**2
    # per edge combined states: (parity1, parity2, positive total) with weights
    def comb(x):
        w={(0,0):{0:1.,1:math.cosh(x)**2-1},(1,0):{1:math.sinh(x)*math.cosh(x)},(0,1):{1:math.sinh(x)*math.cosh(x)},(1,1):{1:math.sinh(x)**2}}
        return [(p,on,v) for p,d in w.items() for on,v in d.items()]
    CE,CG=comb(K),comb(h); num=den=0.
    # ghost edges at a vertex are forced to the parity of its lattice degree; sum over (attached or not)
    G={}
    for p,on,v in CG: G.setdefault(p,[]).append((on,v))
    for st in itertools.product(CE,repeat=len(E)):
        w=1.; d1=[0]*V; d2=[0]*V; par=list(range(V))
        def f(x):
            while par[x]!=x: x=par[x]
            return x
        for (p,on,v),(a,b) in zip(st,E):
            w*=v; d1[a]^=p[0]; d1[b]^=p[0]; d2[a]^=p[1]; d2[b]^=p[1]
            if on: par[f(a)]=f(b)
        flux={}
        for i in seam: r=f(E[i][0]); flux[r]=flux.get(r,0)^st[i][0][0]^st[i][0][1]
        comps={}
        for x in range(V): comps.setdefault(f(x),[]).append(x)
        good=tot=w
        for r,xs in comps.items():
            free=1.; allw=1.
            for x in xs:
                g=dict(G[(d1[x],d2[x])]); allw*=sum(g.values()); free*=g.get(0,0.)
            tot*=allw; good*=allw-(free if flux.get(r,0) else 0.)
        den+=tot; num+=good
    return lhs,num/den
for name,V,E,seam in [('ring of 3',3,[(0,1),(1,2),(2,0)],{2}),('2x3 strip ring',6,[(0,1),(2,3),(4,5),(0,2),(2,4),(4,0),(1,3),(3,5),(5,1)],{5,8})]:
    for K,h in ((.5,0.),(.5,.3),(.9,.1)):
        if V==6 and h==.3: K=.3
        if V==6: # 5^9 states: about 2 million
            pass
        l,r=test(V,E,seam,K,h); print(f'{name:15} K={K} h={h}: cover ratio {l:.15f}  current probability {r:.15f}  diff {l-r:+.1e}',flush=True)
