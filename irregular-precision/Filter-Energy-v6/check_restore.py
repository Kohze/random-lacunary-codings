"""Check the optional prefix restoration against the version 8 project."""
from pathlib import Path
import argparse, os, hashlib, re, subprocess, sys, tempfile
src = Path(__file__).resolve().parent/'compatibility'/'RestoreLegal.lean'
ap = argparse.ArgumentParser()
ap.add_argument('version8',type=Path)
ap.add_argument('--imports', type=Path, help='Matching local development directory containing the .lean and .olean files')
ap.add_argument('--mathlib', type=Path, help='Cached pinned Mathlib checkout for use with --imports')
args = ap.parse_args()
root = args.version8.resolve()
if not (root/'ProjectedFilter.lean').exists(): raise SystemExit('ProjectedFilter module required')
for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
    hh,f = line.split('  ',1)
    if f.endswith('.lean') and hashlib.sha256((root/f).read_bytes()).hexdigest()!=hh: raise SystemExit('v8 manifest mismatch')
if bool(args.imports) != bool(args.mathlib):
    ap.error('Use both --imports and --mathlib or neither')
base = args.mathlib.resolve() if args.mathlib else root
lib = base if args.mathlib else base / '.lake/packages/mathlib'
rev = subprocess.check_output(['git','rev-parse','HEAD'],cwd=lib,text=True).strip()
if rev != 'd13f23b723b8a846827a245b89c10fc7d3f11612':
    raise SystemExit('Wrong Mathlib revision')
if not args.imports:
    subprocess.run(['lake','build','ProjectedFilter'],cwd=root,check=True)
def lake(*cmd):
    return subprocess.check_output(['lake','env',*cmd],cwd=base,encoding='utf8').strip()
tools = Path(lake('lean','--print-prefix')) / 'bin'
version = lake('lean','--version')
if 'version 4.34.1' not in version:
    raise SystemExit(version)
print(version,rev,flush=True)
parts = lake(sys.executable,'-c','import os;print(os.environ["LEAN_PATH"])').split(os.pathsep)
paths = [str((base/d).resolve()) for d in parts if d]
if args.imports:
    directory = args.imports.resolve()
    for f in sorted(root.glob('*.lean')):
        if f.stem == 'Audit':
            continue
        original = directory/f.name
        if f.read_text(encoding='utf8').strip()!=original.read_text(encoding='utf-8-sig').strip():
            raise SystemExit('Mismatched source '+str(f))
        if not original.with_suffix('.olean').is_file():
            raise SystemExit('Missing import '+str(f))
    paths.insert(0,str(directory))
print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
    raise SystemExit('Review prohibited token')
with tempfile.TemporaryDirectory() as tmp:
    wd = Path(tmp)
    (wd/src.name).write_bytes(src.read_bytes())
    def run(*cmd):
        job = subprocess.run([str(tools/cmd[0])+('.exe' if os.name=='nt' else ''),*cmd[1:]],
            env=dict(os.environ, LEAN_PATH=os.pathsep.join([tmp,*paths])),cwd=wd,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
        print(job.stdout,flush=True)
        job.check_returncode()
        return job.stdout
    out=run('lean','-j3','-DwarningAsError=true','-o','RestoreLegal.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != {'restore_legal','restore_conditional'}:
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying RestoreLegal' not in run('leanchecker','-v','RestoreLegal'):
        raise SystemExit('Missing replay')
print('Prefix restoration kernel replay passed.')
