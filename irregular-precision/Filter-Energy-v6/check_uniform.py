"""Check the application lemmas against imports built from this snapshot."""
from pathlib import Path
import argparse, os, hashlib, re, subprocess, sys, tempfile
root = Path(__file__).resolve().parent
src = root / 'application' / 'RestartApplication.lean'
ap = argparse.ArgumentParser()
ap.add_argument('combined',type=Path, help='Merged source tree produced by join_proofs.py')
ap.add_argument('--imports', type=Path, help='Matching local development directory containing the .lean and .olean files')
ap.add_argument('--mathlib', type=Path, help='Cached pinned Mathlib checkout for use with --imports')
args = ap.parse_args()
if bool(args.imports) != bool(args.mathlib):
    ap.error('Use both --imports and --mathlib or neither')
base = args.mathlib.resolve() if args.mathlib else args.combined.resolve()
lib = base if args.mathlib else base / '.lake/packages/mathlib'
rev = subprocess.check_output(['git','rev-parse','HEAD'],cwd=lib,text=True).strip()
if rev != 'd13f23b723b8a846827a245b89c10fc7d3f11612':
    raise SystemExit('Wrong Mathlib revision')
combined = args.combined.resolve()
if (combined/'Audit.lean').read_bytes() != (root/'compatibility/Combined.lean').read_bytes():
    raise SystemExit('Unexpected joint import inventory')
for f in root.glob('*.lean'):
    if f.name != 'Audit.lean' and (combined/f.name).read_bytes()!=f.read_bytes():
        raise SystemExit('Mismatched combined file '+str(f))
if not args.imports:
    subprocess.run(['lake','build',*['ChainAC', 'EnergyDecay', 'FilterData', 'JointFilter', 'LiveMeasurable', 'OpeningBound', 'ProductChannel', 'SeedTilt', 'AllPrefixes', 'CodingReduction', 'MaskedPiece', 'SparseCount','FiberUpdate','ResetEnergy','SeedIdentity','SeedReset','BinEnergy','ProjectedFilter','PairReset',*['BlockPartition', 'FilterChain', 'SparseCount', 'StartBound'],*['ChainAC', 'ChainTail', 'HistoryEnergy', 'ResetBlocks'],*['LabelPartition', 'ProductChannel', 'SparseCount']]],cwd=combined,check=True)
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
    for f in sorted(combined.glob('*.lean')):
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

    src = root/'application'/'GaussianApplication.lean'
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
        raise SystemExit('Review prohibited token')
    (wd/src.name).write_bytes(src.read_bytes())
    out=run('lean','-j3','-DwarningAsError=true','-o','GaussianApplication.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != set(['FilterChain.Aligns.window', 'FilterChain.Aligns.gain', 'FilterChain.Aligns.charges', 'FilterChain.Aligns.safe', 'FilterChain.Restarts.grows_cubic', 'FilterChain.Restarts.safe_meas', 'FilterChain.Restarts.grows_meas', 'FilterChain.Restarts.from_scores', 'FilterChain.Restarts.gaussian_absolute_continuity', 'FilterChain.trim_bound', 'FilterChain.visible_bound', 'FilterChain.visible_measurable', 'FilterChain.visible_report', 'FilterChain.visible_past', 'FilterChain.cover_visible', 'FilterChain.range_linear', 'FilterChain.range_polynomial', 'FilterChain.visible_error', 'FilterChain.align_letters', 'FilterChain.Restarts.thinned_absolute_continuity']):
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying GaussianApplication' not in run('leanchecker','-v','GaussianApplication'):
        raise SystemExit('Missing replay')
    src = root/'application'/'SeedApplication.lean'
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
        raise SystemExit('Review prohibited token')
    (wd/src.name).write_bytes(src.read_bytes())
    out=run('lean','-j3','-DwarningAsError=true','-o','SeedApplication.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != set(['reset_mass', 'reset_support', 'reset_joint', 'Report.support_bin', 'Report.kernel_facts', 'Report.kernel_energy', 'Report.smooth_measurable', 'Report.smooth_mass', 'Report.smooth_finite', 'Report.first_seed', 'prior_test', 'Report.first_fiber']):
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying SeedApplication' not in run('leanchecker','-v','SeedApplication'):
        raise SystemExit('Missing replay')
    src = root/'application'/'RawApplication.lean'
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
        raise SystemExit('Review prohibited token')
    (wd/src.name).write_bytes(src.read_bytes())
    out=run('lean','-j3','-DwarningAsError=true','-o','RawApplication.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != set(['first_sum', 'prior_pair', 'FilterChain.Restarts.enter_measurable', 'FilterChain.Restarts.raw_formula', 'FilterChain.Restarts.coord_first', 'FilterChain.Restarts.first_test', 'FilterChain.Restarts.first_event', 'FilterChain.Restarts.first_ae', 'FilterChain.Restarts.first_project', 'FilterChain.Restarts.first_safe', 'FilterChain.Restarts.raw_scales', 'FilterChain.Restarts.raw_from_scores', 'FilterChain.Restarts.raw_ac', 'FilterChain.Restarts.raw_thinned_ac']):
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying RawApplication' not in run('leanchecker','-v','RawApplication'):
        raise SystemExit('Missing replay')
    src = root/'application'/'PhysicalApplication.lean'
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
        raise SystemExit('Review prohibited token')
    (wd/src.name).write_bytes(src.read_bytes())
    out=run('lean','-j3','-DwarningAsError=true','-o','PhysicalApplication.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != set(['FilterChain.visible_succ', 'FilterChain.prod_phase_exp', 'FilterChain.hidden_next', 'FilterChain.split_log', 'FilterChain.location_eq', 'FilterChain.location_hidden', 'FilterChain.location_physical', 'Rows.positive_real', 'Rows.nonneg', 'Rows.tilt', 'Rows.mean', 'Rows.log_upper', 'Rows.ratio_measurable', 'Rows.factor_measurable', 'Rows.step_nonneg', 'Rows.step_mean', 'Rows.law_tilt', 'Rows.law_measurable', 'FilterChain.Restarts.MatchesRows.blind', 'FilterChain.Restarts.MatchesRows.actual', 'FilterChain.Restarts.MatchesRows.same', 'Rows.scales', 'Rows.legal_output', 'Rows.positive_output', 'FilterChain.Restarts.after_start', 'FilterChain.Restarts.safe_suffix', 'FilterChain.Restarts.push_measurable', 'FilterChain.Restarts.push_event', 'FilterChain.Restarts.MatchesRows.agree', 'FilterChain.Restarts.MatchesRows.transfer_safe', 'FilterChain.Restarts.MatchesRows.identity', 'FilterChain.Restarts.MatchesRows.physical_ac', 'FilterChain.Restarts.MatchesRows.align', 'FilterChain.Restarts.path_support', 'FilterChain.Restarts.MatchesRows.cap_inputs', 'FilterChain.Restarts.MatchesRows.convergence']):
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying PhysicalApplication' not in run('leanchecker','-v','PhysicalApplication'):
        raise SystemExit('Missing replay')
    src = root/'application'/'ModelApplication.lean'
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
        raise SystemExit('Review prohibited token')
    (wd/src.name).write_bytes(src.read_bytes())
    out=run('lean','-j3','-DwarningAsError=true','-o','ModelApplication.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != set(['BandLaw.height', 'BandLaw.support', 'BandLaw.restricted', 'BandLaw.weight', 'BandLaw.H_nonneg', 'BandLaw.positive', 'BandLaw.unit', 'FilterChain.location_measurable', 'FilterChain.location_past', 'FilterChain.location_reset', 'FilterChain.location_open', 'Rows.cuts', 'Rows.mass_pos', 'Rows.average', 'Rows.column_step', 'Rows.oscillation', 'Rows.fresh', 'Rows.ceiling_le', 'Rows.ceiling_nonneg', 'Rows.peak_one', 'Rows.step_peak', 'Rows.centered', 'Rows.step_joint', 'Rows.uniform_oscillation', 'Rows.fresh_total', 'RowModel.next', 'RowModel.interior', 'RowModel.Input.calibrated', 'RowModel.Input.response', 'RowModel.Input.coefficient', 'RowModel.Input.matches', 'RowModel.logMax_nonneg', 'RowModel.bounded', 'RowModel.Input.cover', 'RowModel.Assembly.physical']):
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying ModelApplication' not in run('leanchecker','-v','ModelApplication'):
        raise SystemExit('Missing replay')
    src = root/'application'/'UniformApplication.lean'
    print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',src.read_text(encoding='utf8')):
        raise SystemExit('Review prohibited token')
    (wd/src.name).write_bytes(src.read_bytes())
    out=run('lean','-j3','-DwarningAsError=true','-o','UniformApplication.olean',src.name)
    reports = re.findall(r"'Irregular\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
    if {n for n,_ in reports} != set(['PolyCost.lower', 'PolyCost.nonneg', 'PolyCost.const', 'PolyCost.time', 'PolyCost.mul', 'PolyCost.add', 'PolyCost.exponential', 'sparse_index', 'PolyCost.square_bound', 'FilterChain.assignment', 'RowModel.envelope_poly', 'RowModel.price_poly', 'RowModel.radius_le', 'RowModel.fresh_le', 'RowModel.Input.price_le', 'RowModel.allowance', 'RowModel.Allowance.bound', 'RowModel.Allowance.budget', 'OpeningLaw.start', 'OpeningLaw.square_joint', 'OpeningLaw.finite_joint', 'OpeningLaw.energy_bound', 'RowModel.AtReset.run_next', 'RowModel.construct', 'RowModel.Assembly.side', 'RowModel.convergence']):
        raise SystemExit('Missing results')
    if any(set(map(str.strip,deps.split(',')))-{'propext','Classical.choice','Quot.sound'} for _,deps in reports):
        raise SystemExit('Unexpected axioms')
    if 'replaying UniformApplication' not in run('leanchecker','-v','UniformApplication'):
        raise SystemExit('Missing replay')
print('Uniform application kernel replay passed.')
