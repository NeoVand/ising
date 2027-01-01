"""Run from repo or unpacked root. Set --reuse to reuse root's verified work."""
from pathlib import Path
from argparse import ArgumentParser
import subprocess,os,re
cli=ArgumentParser()
cli.add_argument('--reuse',action='store_true')
cli.add_argument('--record',action='store_true')
cli.add_argument('modules',nargs='*')
a=cli.parse_args()
here=Path(__file__).resolve().parent
root=here.parents[2]
project=root/'lean'
out=root/'tmp/push/17'
out.mkdir(exist_ok=True,parents=True)
base=root/'tmp/closure/replay' if a.reuse else out/'base'
if not a.reuse:
    subprocess.run(['python3','research/loops/verify.py','--keep',str(base),'WindOdd','MassRatio'],cwd=root,check=True)
env=os.environ.copy()
env['PATH']=str(Path.home()/'.elan/bin')+os.pathsep+env['PATH']
env['LEAN_PATH']=os.pathsep.join(map(str,[out,base,project/'.lake/build/lib/lean']+
    [p/'.lake/build/lib/lean' for p in (project/'.lake/packages').iterdir() if p.is_dir()]))
total=0
for name in a.modules or ['BulkBridge','Directional','Stable','Homogeneous','PhysicalCell','CubicTorus']:
    src=here/(name+'.lean')
    text=src.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b',text)
    cmd=['lean','-j2','-DwarningAsError=true','-R',str(here),'-o',str(out/(name+'.olean')),str(src)]
    run=subprocess.run(cmd,cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if run.returncode:
        print(run.stdout)
        raise SystemExit(1)
    targets=re.findall(r'^#print axioms (\S+)',text,re.M)
    if not targets or len(targets)!=len(run.stdout.splitlines()):
        print(run.stdout)
        raise ValueError('Missing proof check')
    for k,line in zip(targets,run.stdout.splitlines()):
        if line==f"'{k}' does not depend on any axioms":continue
        prefix=f"'{k}' depends on axioms: ["
        assert line.startswith(prefix) and line.endswith(']') and set(line[len(prefix):-1].split(', '))<={'propext','Classical.choice','Quot.sound'},line
    dest=src.with_suffix('.txt')
    if a.record:dest.write_text(run.stdout)
    assert dest.read_text()==run.stdout
    total+=len(targets)
    print('PASS',name,len(targets),flush=True)
print('PASS',total,'new reports')
