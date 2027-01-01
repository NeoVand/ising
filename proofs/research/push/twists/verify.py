"""Replay the arithmetic of the ten-percent contraction, using pinned Lean."""
import os,re,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parents[2]
project=root/'lean'
env=os.environ.copy()
env['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+env['PATH']
env['LEAN_PATH']=os.pathsep.join(map(str,[project/'.lake/build/lib/lean']+
    [p/'.lake/build/lib/lean' for p in (project/'.lake/packages').iterdir() if p.is_dir()]))
src=here/'ThresholdTest.lean'
s=src.read_text()
assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',s)
p=subprocess.run(['lean','-j2','-DwarningAsError=true',str(src)],cwd=project,env=env,text=True,stdout=subprocess.PIPE)
print(p.stdout,end='')
if p.returncode: raise SystemExit(p.returncode)
names=re.findall(r'^#print axioms (\S+)',s,re.M)
assert names and len(names)==len(p.stdout.splitlines())
for n,l in zip(names,p.stdout.splitlines()):
 pre=f"'{n}' depends on axioms: ["
 assert l.startswith(pre) and set(l[len(pre):-1].split(', '))<={'propext','Quot.sound','Classical.choice'}


assert p.stdout==src.with_suffix(".txt").read_text()
