"""Run from any directory. Python 3.10+ and NumPy. No writes to the source tree."""
import sys,subprocess,math,re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here=Path(__file__).resolve().parent
cases=[
('prime','prime.py'),('cores','cores.py 14'),('triple','triple.py'),
('residual','residual.py'),('rank','rank.py'),('positive','positive.py'),('cactus','cactus.py'),
('turns/interactions','turns/interactions.py 3 1/2'),('turns/zero','turns/interactions.py 5 1'),
('turns/returns','turns/returns.py'),('turns/jets','turns/jets.py 14'),
('turns/integral','turns/integral.py'),
*((f'bubbles/{t}',f'bubbles/{t}.py') for t in ('wick_check','counts','bracket','diagnostics'))]
def compare(pair):
    key,cmd=pair
    r=subprocess.run([sys.executable,'-B',*cmd.split()],cwd=here,stdout=subprocess.PIPE,text=True,check=True)
    want=here.joinpath(key+'.txt').read_text()
    got=r.stdout
    if key=='prime':
        for s in (want,got): assert 'floating pressure' in s
        assert want.split('floating pressure')[0]==got.split('floating pressure')[0]
    if key in ('turns/integral','bubbles/diagnostics','prime'):
        pat=r'(?<![\w/])[-+]?(?:\d+\.\d*|\d+\.?\d*[Ee][-+]?\d+)(?:[Ee][-+]?\d+)?'
        assert re.sub(pat,'#',want)==re.sub(pat,'#',got),key
        for a,b in zip(re.findall(pat,want),re.findall(pat,got)):
            assert math.isclose(float(a),float(b),abs_tol=2e-10,rel_tol=2e-8),(key,a,b)
    elif want!=got: raise ValueError((key,got[:400]))
    print('PASS',cmd,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    with ThreadPoolExecutor(max_workers=3) as p: list(p.map(compare,cases))
    print('PASS',len(cases),'outputs')

