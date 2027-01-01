"""Compile the local proofs with the repo's pinned Lean, including the joins.
No edits under lean/. Use --keep to retain object files outside the sources.
"""
import argparse
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
import re
import tempfile
import difflib

here=Path(__file__).resolve().parent
root=here.parents[1]
project=root/'lean'
parser=argparse.ArgumentParser()
parser.add_argument('--keep',type=Path)
parser.add_argument('--record',action='store_true')
parser.add_argument('--jobs',type=int,default=3)
parser.add_argument('names',nargs='*')
args=parser.parse_args()
scratch=tempfile.TemporaryDirectory()
out=(args.keep or Path(scratch.name)).resolve()
out.mkdir(exist_ok=True,parents=True)
env=os.environ.copy()
env['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+env['PATH']
env['LEAN_PATH']=os.pathsep.join(map(str,[out,project/'.lake/build/lib/lean']+
    [p/'.lake/build/lib/lean' for p in (project/'.lake/packages').iterdir() if p.is_dir()]))
def compile_one(name):
    folder=root/'unified' if name in ('Diagonal','Sides') else here
    src=folder/(name+'.lean')
    body=src.read_text()
    if re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',body):
        raise ValueError('Inspect possible trust bypass in '+name)
    cmd=['lean','-j2','-DwarningAsError=true','-R',str(folder),'-o',str(out/(name+'.olean')),str(src)]
    run=subprocess.run(cmd,env=env,cwd=project,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=run.stdout
    if args.keep:
        (out/(name+'.log')).write_text(log)
    if run.returncode:
        raise RuntimeError(name+' failed\n'+log[:2500])
    targets=re.findall(r'^#print axioms (\S+)',body,re.M)
    if not targets: raise ValueError('No checks for '+name)
    lines=log.splitlines()
    if len(lines)!=len(targets): raise ValueError(log[:1300])
    for t,l in zip(targets,lines):
        if l==f"'{t}' does not depend on any axioms": continue
        prefix=f"'{t}' depends on axioms: ["
        if not (l.startswith(prefix) and l.endswith(']') and
                set(l[len(prefix):-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}):
            raise ValueError(l)
    dest=src.with_suffix('.txt')
    if args.record and folder==here:
        dest.write_text(log)
    elif dest.read_text()!=log:
        raise ValueError(''.join(difflib.unified_diff(dest.read_text().splitlines(True),lines)))
    print(f'PASS {name}: {len(lines)} declarations',flush=True)
    return len(lines)
print(subprocess.check_output(['lean','--version'],env=env,cwd=project,text=True).strip(),flush=True)
first=['Diagonal','Sides','Cover','Tower','Band','Face','Reveal','Detection','Laplace']
requires={'Bridge':['Band','Detection','Laplace','Tower'],
          'Geometry':['Cover','Tower'], 'Buffer':['Cover'], 'Tubes':['Cover'],
          'Local':['Bridge'], 'Finish':['Geometry','Diagonal']}
available=first+list(requires)
names=set(args.names or available)
if not names.issubset(available):
    parser.error('Unknown modules: '+', '.join(sorted(names.difference(available))))
for name in reversed(available):
    if name in names:
        names.update(requires.get(name,[]))
reports={}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while names:
        stage=[n for n in available if n in names and all(d in reports for d in requires.get(n,[]))]
        if not stage:
            raise ValueError('Dependency cycle')
        reports.update(zip(stage,pool.map(compile_one,stage)))
        names.difference_update(stage)
print(f'PASS {sum(reports.values())} axiom reports, {len(reports)} compiled files')
