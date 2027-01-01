"""Integer Taylor check of the two possible pole locations on 3 by 3 sections.
No mass, spin expansion, or field-polynomial data are read.
"""
from planes import inside, orbits
from series import mul,div

def transfer_test(f,kmax=3,length=18):
    y=1+f
    n=len(orbits)
    I=range(n)
    size=[o[0].bit_count() for o in orbits]
    E=[inside(o[0]) for o in orbits]
    m=2*length+kmax+5
    L=[[sum(y**(E[j]+(o[0]&b).bit_count()) for b in orbits[j]) for j in I] for o in orbits]
    def apply(v):
        return [[sum(row[j]*v[j][l-size[j]] for j in I if size[j]<=l)
                 for l in range(m+1)] for row in L]
    # Perron recursion with vacuum coordinate fixed to unity
    r=[[1]+[0]*m for i in I]
    lam=[1]+[0]*m
    for l in range(1,m+1):
        c=[sum(row[j]*r[j][l-size[j]] for j in I if 0<size[j]<=l) for row in L]
        lam[l]=c[0]
        for i in I:
            r[i][l]=c[i]-sum(lam[j]*r[i][l-j] for j in range(1,l+1))
    assert apply(r)==[mul(lam,row,m) for row in r]
    def prod(a,b):
        s=[0]*(m+1)
        for i in I:
            for j,x in enumerate(mul(a[i],b[i],m-size[i])):
                s[size[i]+j]+=len(orbits[i])*y**E[i]*x
        return s
    mark=[[x*size[i] for x in r[i]] for i in I]
    mu=div(prod(r,mark),prod(r,r),m)
    v=[[a-b for a,b in zip(mark[i],mul(mu,r[i],m))] for i in I]
    assert not any(prod(r,v))
    den=prod(v,v)
    u=v
    a=[[1]]
    j=[None]
    for t in range(1,length+3):
        u=[div(row,lam,m) for row in apply(u)]
        a.append(div(prod(v,u)[1:],den[1:],m-1))
        q=a[-1][:]
        for l in range(1,t):
            q=[b-c for b,c in zip(q,mul(j[l],a[t-l],m-1))]
        if t>1:
            assert not any(q[:2*t+1])
            assert q[2*t+1]==8*f**(2*t+2)*y**(t-1)
        j.append(q)
    # Four common-neighbour displacements of multiplicity 2, divided by two.
    det=[x-y for x,y in zip(mul(j[2],j[4],16),mul(j[3],j[3],16))]
    assert not any(det[:16]) and det[16]==8*f**6*y * 8*f**6*(f+4)**2 * f**6
    A=f*f
    B=A*y
    denom=[1]
    for k in range(kmax+1):
        denom=mul(denom,[1,-B],len(denom))
        if k>=2:denom=mul(denom,[1,-A],len(denom))
        count=1+max(k,3*k-3)
        h=[j[l+2][2*l+5+k] for l in range(length)]
        result=mul(h,denom,length-1)
        assert not any(result[count:])
        print('f',f,'order',k,'numerator',*result[:count],
              'further zeros',length-(count))
if __name__=='__main__':
    for f in [1,2,3]:transfer_test(f)
