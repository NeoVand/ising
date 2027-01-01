"""Replay calculations without editing the stored transcripts."""
from pathlib import Path
import subprocess
import sys
import math
here=Path(__file__).resolve().parent
tests=[
    ('independent/certificate',False,[]),
    ('independent/blocks',False,[]),
    ('independent/scope',False,[]),
    ('surface',False,[]),
    ('independent/finite',True,[]),
    ('independent/bulk',True,[]),
    ('independent/messages',True,['24','48','6']),
    ('field_check',True,[]),
    ('pressure',True,[]),
]
def compare(a,b):
    if a==b: return
    xs,ys=a.split(),b.split()
    assert len(xs)==len(ys)
    for x,y in zip(xs,ys):
        if x==y:continue
        assert math.isclose(float(x),float(y),abs_tol=5.e-13,rel_tol=2.e-9),(x,y)
for name,uv,args in tests:
    run=['uv','run'] if uv else [sys.executable,'-B']
    output=subprocess.check_output([*run,name+'.py',*args],cwd=here,text=True)
    prior=(here/(name+'.txt')).read_text()
    if name in ['pressure','independent/certificate','independent/blocks']:
        assert output==prior
    else:compare(output,prior)
    print('PASS',name, 'exact transcript' if output==prior else 'within tolerance',flush=True)
print('PASS',len(tests),'calculation transcripts')

