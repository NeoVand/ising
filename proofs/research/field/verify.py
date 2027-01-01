"""Run with --reuse after building the earlier Lean source dependencies."""
from pathlib import Path
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import subprocess,os,re
cli=ArgumentParser()
cli.add_argument('--reuse',action='store_true')
cli.add_argument('--record',action='store_true')
cli.add_argument('--jobs',type=int,default=2)
cli.add_argument('names',nargs='*')
a=cli.parse_args()
here=Path(__file__).resolve().parent
root=here.parents[1]
project=root/'lean'
out=root/'tmp/field/oleans'
out.mkdir(exist_ok=True,parents=True)
base=root/'tmp/closure/replay'
if not a.reuse:
    subprocess.run(['python3','research/loops/verify.py','--keep',str(base)],cwd=root,check=True)
    subprocess.run(['python3','research/push/17/verify.py','--reuse'],cwd=root,check=True)
    subprocess.run(['python3','research/push/twists/verify.py'],cwd=root,check=True)
    subprocess.run(['python3','research/field/lee/verify_lee.py'],cwd=root,check=True)
env=os.environ.copy()
env['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+env['PATH']
env['LEAN_PATH']=os.pathsep.join(map(str,[out,root/'tmp/push/17',base,project/'.lake/build/lib/lean']+
    [p/'.lake/build/lib/lean' for p in (project/'.lake/packages').iterdir() if p.is_dir()]))
files=sorted(here.rglob('*.lean'))
sources={p.stem:p for p in files}
assert len(sources)==len(files)
deps={n:set(re.findall(r'^(?:public )?import (\S+)',s.read_text(),re.M)).intersection(sources) for n,s in sources.items()}
names=set(a.names or sources)
assert names.issubset(sources),names-set(sources)
while not all(deps[n]<=names for n in names):names |= set.union(*(deps[n] for n in names))
def verify(name):
    src=sources[name]
    text=src.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',text)
    obj=out/(name+'.olean')
    obj.unlink(missing_ok=True)
    cmd=['lean','-j2','-DwarningAsError=true','-R',str(src.parent),'-o',str(obj),str(src)]
    run=subprocess.run(cmd,cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if run.returncode:
        print(run.stdout,flush=True)
        raise SystemExit(1)
    targets=re.findall(r'^#print axioms (\S+)',text,re.M)
    assert targets and len(targets)==len(run.stdout.splitlines()),run.stdout
    for k,line in zip(targets,run.stdout.splitlines()):
        if line==f"'{k}' does not depend on any axioms":continue
        prefix=f"'{k}' depends on axioms: ["
        assert line.startswith(prefix) and line.endswith(']') and set(line[len(prefix):-1].split(', '))<={'propext','Classical.choice','Quot.sound'},line
    dest=src.with_suffix('.txt')
    if a.record:dest.write_text(run.stdout)
    assert dest.read_text()==run.stdout,name
    print('PASS',name,len(targets),flush=True)
    return len(targets)
reports={}
print(subprocess.check_output(['lean','--version'],env=env,cwd=project,text=True).strip(),flush=True)
with ThreadPoolExecutor(a.jobs) as pool:
    while names:
        stage=sorted(n for n in names if not deps[n].intersection(names))
        assert stage,'cycle'
        reports.update(zip(stage,pool.map(verify,stage)))
        names.difference_update(stage)
print('PASS',sum(reports.values()),'reports in',len(reports),'modules')
