"""Reduce positive spectral weights to crossover diagnostics in integer layers."""
import csv
from math import exp
from pathlib import Path
here=Path(__file__).resolve().parent
def analyze(row):
    E1,E2,E3,f1,f2=[row[k] for k in ['E1','E2','E3','f1','f2']]
    assert E3>=E2>E1 and f1>0 and f1+f2<=1+1.e-12
    other=max(0.,1.-f1-f2)
    def bounds(r):
        lead2=f2*exp(-r*(E2-E1))
        tail=other*exp(-r*(E3-E1))
        return f1/(f1+lead2+tail),f1/(f1+lead2)
    a=next(r for r in range(1001) if bounds(r)[1]>=.5)
    b=next(r for r in range(a,1001) if bounds(r)[0]>=.5)
    return [a,b,*bounds(row['n']),*bounds(max(0,b-1)),*bounds(b)]
def main():
    data={}
    for file in ['trivial_scan.csv','trivial_fine.csv']:
        with open(here/file) as f:
            for row in csv.DictReader(f):
                row={k:float(v) for k,v in row.items()}
                data[row['n'],row['h']]=row
    fields=list(next(iter(data.values())))+'r_lo r_hi share_n_lo share_n_hi before_lo before_hi after_lo after_hi'.split()
    with open(here/'diagnostics.csv','w') as f:
        wr=csv.writer(f)
        wr.writerow(fields)
        for key in sorted(data):
            row=data[key]
            values=analyze(row)
            wr.writerow([*row.values(),*values])
            row.update(zip(fields[-8:],values))
    for n in (3,4,5):
        group=[r for r in data.values() if r['n']==n]
        print(n,'samples',len(group),'max relative residual',max(r['residual'] for r in group))
        for col in ['gap','f1','r_hi']:
            opt=max if col=='r_hi' else min
            d=opt(group,key=lambda x:x[col])
            print('  extremum',col,d['h'],d[col])
        print('  ambiguous integer crossovers',sum(r['r_lo']!=r['r_hi'] for r in group))
    print('n=5 h=.042',data[5,.042])
if __name__=='__main__': main()
