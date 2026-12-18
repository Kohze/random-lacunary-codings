"""Check the application lemmas against imports built from this snapshot."""
from pathlib import Path
import argparse, os, hashlib, re, subprocess, sys, tempfile
root = Path(__file__).resolve().parent
src = root / 'application' / 'RestartApplication.lean'
ap = argparse.ArgumentParser()
ap.add_argument('--imports', type=Path, help='Matching local development directory containing the .lean and .olean files')
ap.add_argument('--mathlib', type=Path, help='Cached pinned Mathlib checkout for use with --imports')
args = ap.parse_args()
if bool(args.imports) != bool(args.mathlib):
    ap.error('Use both --imports and --mathlib or neither')
base = args.mathlib.resolve() if args.mathlib else root
lib = base if args.mathlib else base / '.lake/packages/mathlib'
rev = subprocess.check_output(['git','rev-parse','HEAD'],cwd=lib,text=True).strip()
if rev != 'd13f23b723b8a846827a245b89c10fc7d3f11612':
    raise SystemExit('Wrong Mathlib revision')
if not args.imports:
    subprocess.run(['lake','build',*['ChainAC', 'EnergyDecay', 'FilterData', 'JointFilter', 'LiveMeasurable', 'OpeningBound', 'ProductChannel', 'SeedTilt']],cwd=root,check=True)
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
    out=run('lean','-j3','-DwarningAsError=true','-o','RestartApplication.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != set(['suffix_same', 'suffix_same_real', 'eventTest_measurable', 'eventTest_bound', 'seed_event_full', 'seed_event', 'seed_event_pair', 'first_delta_bound_ae', 'FilterChain.opening_bound_ae', 'start_limit', 'FilterChain.Restarts.move_measurable', 'FilterChain.Restarts.coord_add', 'FilterChain.Restarts.coord_past', 'FilterChain.Restarts.signal_shift', 'FilterChain.Restarts.signal_past', 'FilterChain.Restarts.density_mass', 'FilterChain.Restarts.density_past', 'FilterChain.Restarts.seed_trace', 'FilterChain.Restarts.seed_energy', 'FilterChain.Restarts.lateFailure_measurable', 'FilterChain.Restarts.lateFailure_antitone', 'FilterChain.Restarts.realized_add', 'FilterChain.Restarts.charge_le', 'FilterChain.Restarts.safe_shift', 'FilterChain.Restarts.move_rejected_subset', 'FilterChain.Restarts.rejected_admissible', 'FilterChain.Restarts.event_test_bounded', 'FilterChain.Restarts.test_bound', 'FilterChain.Restarts.law_eq', 'FilterChain.Restarts.test_past', 'FilterChain.Restarts.test_shift', 'FilterChain.Restarts.open_estimate', 'FilterChain.Restarts.event_shift', 'FilterChain.Restarts.projected_shift', 'FilterChain.Restarts.loss_limit', 'FilterChain.Restarts.law_legal', 'FilterChain.Restarts.dates_grow', 'FilterChain.Restarts.small_limit', 'FilterChain.Restarts.absolute_continuity', 'FilterChain.Restarts.scales_preserved', 'FilterChain.Restarts.later_drop', 'FilterChain.Restarts.suffix_absolute_continuity']):
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying RestartApplication' not in run('leanchecker','-v','RestartApplication'):
        raise SystemExit('Missing replay')
print('Application kernel replay passed.')
