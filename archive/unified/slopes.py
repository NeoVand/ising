"""Adjacent logarithmic slopes in Fig. 4 using joint.py's raw chain totals."""
from math import log,hypot
from statistics import mean
from joint import read,se
import sys

def slopes():
    prob={}
    for n,rr in read().items():
        N=32768*{6:8,7:16}.get(n,1)
        for name,col,scale in [('axis',0,3),('union',3,1)]:
            x=[sum(rr[i,k][1][col] for k in [0,1])/(N*scale) for i in range(16)]
            prob[n,name]=mean(x),se(x)/mean(x)
    print('n   log(q(n)/q(n+1))   SE    log(u(n)/u(n+1))  SE')
    for n in range(3,7):
        terms=[]
        for label in ['axis','union']:
            a,b=prob[n,label]
            c,d=prob[n+1,label]
            terms.extend([log(a/c),hypot(b,d)])
        print(n,*(f'{x:.8f}' for x in terms))
    print('u = probability of any odd winding. Adjacent slopes share one size.')
    if '--transfer' in sys.argv:
        from field_spectrum import spectrum
        print('n   cylinder gap   exact single-axis winding probability   p_n')
        for n in [2,3,4]:
            w=spectrum(n,return_eigenvalues=True,field=.10)
            p=(w/w[0])**n
            print(n,log(w[0]/w[1]),1-(p@p)/sum(p)**2,(n*log(w[0])+log(sum(p)))/n**3,flush=True)
if __name__=='__main__':
    slopes()

