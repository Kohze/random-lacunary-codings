"""Recompile isolated sources, audit every exported theorem and run leanchecker."""
from pathlib import Path
import argparse, concurrent.futures, hashlib, os, re, subprocess, sys, tempfile
from time import monotonic

import threading
import builtins
lock = threading.Lock()
def print(*args, **kwargs):
    with lock:
        builtins.print(*args, **kwargs)

root = Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument("--mathlib", type=Path, help="Prebuilt checkout at pinned revision")
ap.add_argument("--fresh", action="store_true", help="Replay transitive imports as well")
ap.add_argument("--jobs", type=int, default=2, help="Maximum concurrent Lean processes")
args = ap.parse_args()
wd = args.mathlib.resolve() if args.mathlib else root
package = wd if args.mathlib else wd / ".lake/packages/mathlib"
rev = subprocess.check_output(["git","rev-parse","HEAD"], cwd=package, text=True).strip()
if rev != "d13f23b723b8a846827a245b89c10fc7d3f11612":
    raise SystemExit("Incorrect mathlib revision")

def lake(*cmd):
    return subprocess.check_output(["lake","env",*cmd],cwd=wd,encoding="utf-8").strip()

tools = Path(lake("lean","--print-prefix")) / "bin"
version = lake("lean","--version")
if "version 4.34.1" not in version:
    raise SystemExit(version)
print(version, rev, flush=True)
paths = lake(sys.executable,"-c",'import os; print(os.environ["LEAN_PATH"])')
paths = os.pathsep.join(str((wd / part).resolve()) for part in paths.split(os.pathsep) if part)
allowed = {"propext","Classical.choice","Quot.sound"}
sources = {f.stem: f.read_bytes() for f in sorted(root.glob("*.lean"))}
imports = {m: set(re.findall(r"^import (\w+)", b.decode(), re.M)) & sources.keys()
           for m,b in sources.items()}
if imports["Audit"] != sources.keys() - {"Audit"}:
    raise SystemExit("Audit must import every proof module")
def public_names(src):
    stack=[]
    result=[]
    for line in src.splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        if line.startswith('end '):
            assert stack.pop()==line.split()[1],line
        match=re.match(r'^(?:@\[[^\n]*?\]\s+)?(?:theorem|lemma) ([^\s(:{]+)',line)
        if match:
            result.append('.'.join(stack+[match.group(1)]))
    return result
names = {name for b in sources.values() for name in public_names(b.decode())}
if names != set(['Irregular.intervalWave_measurable', 'Irregular.averaged_kernel', 'Irregular.continuous_band', 'Irregular.tile_bound', 'Irregular.band_plancherel', 'Irregular.single_bin_energy', 'Irregular.total_bin_energy', 'Irregular.bin_density_mass', 'Irregular.total_bin_mass', 'Irregular.posterior_bin', 'Irregular.splice_preserves', 'Irregular.integrate_history', 'Irregular.FilterChain.block_before', 'Irregular.FilterChain.block_cover', 'Irregular.FilterChain.block_product', 'Irregular.block_square', 'Irregular.read_bound', 'Irregular.scalar_response_bound', 'Irregular.FilterBlock.budgetWeighted_measurable', 'Irregular.FilterBlock.budget_energy', 'Irregular.capped_innovation', 'Irregular.FilterChain.chain_absolute_continuity', 'Irregular.FilterChain.Reports.live_event', 'Irregular.FilterChain.entering_mass', 'Irregular.FilterChain.gate_measurable', 'Irregular.FilterChain.gate_bound', 'Irregular.FilterChain.selected_bound', 'Irregular.FilterChain.outgoing_eq', 'Irregular.FilterChain.outgoing_mass', 'Irregular.FilterChain.innovation_measurable', 'Irregular.FilterChain.innovation_refresh', 'Irregular.FilterChain.innovation_square', 'Irregular.FilterChain.Budget.signal_measurable', 'Irregular.FilterChain.Budget.signal_nonneg', 'Irregular.FilterChain.Budget.signal_mean', 'Irregular.FilterChain.Budget.letters_prob', 'Irregular.FilterChain.Budget.signal_block', 'Irregular.FilterChain.Budget.signal_product', 'Irregular.FilterChain.innovation_bound', 'Irregular.FilterChain.innovation_series', 'Irregular.channel_kernel', 'Irregular.periodic_oscillation', 'Irregular.channel_oscillation', 'Irregular.intervalWave_periodic', 'Irregular.intervalWave_eq', 'Irregular.intervalWave_mean', 'Irregular.centered_mean', 'Irregular.cap_iff', 'Irregular.capped_class_bounds', 'Irregular.class_cancel', 'Irregular.class_cut_measurable', 'Irregular.class_history', 'Irregular.ClassPath.start_majorant', 'Irregular.ClassPath.delta_majorant', 'Irregular.class_index_mem', 'Irregular.sum_classOutput', 'Irregular.class_spread', 'Irregular.class_sum_bound', 'Irregular.classWords_card', 'Irregular.classWords_zero', 'Irregular.classWords_empty', 'Irregular.clipped_kernel', 'Irregular.completed_class', 'Irregular.conditional_tail', 'Irregular.conditional_singular', 'Irregular.through_measurable', 'Irregular.cut_measurable', 'Irregular.survived_iff', 'Irregular.cut_energy', 'Irregular.cut_past', 'Irregular.cut_spread_int', 'Irregular.cut_nonneg', 'Irregular.cut_first', 'Irregular.cut_update', 'Irregular.cut_final_class', 'Irregular.decay_estimate', 'Irregular.weight_bounds', 'Irregular.weight_square', 'Irregular.periodic_dilation_memLp', 'Irregular.periodic_dilation_bound', 'Irregular.response_L2_limit', 'Irregular.direct_kernel', 'Irregular.kernel_majorant', 'Irregular.direct_response', 'Irregular.FilterChain.total_decay', 'Irregular.innovation_of_square', 'Irregular.FilterChain.rejected_measurable', 'Irregular.FilterChain.rejected_contains', 'Irregular.FilterChain.Reports.event_bound', 'Irregular.fiber_sum', 'Irregular.fiber_update', 'Irregular.FilterBlock.result_congr', 'Irregular.FilterBlock.result_regular', 'Irregular.FilterBlock.advance_splice', 'Irregular.Incoming.energy_nonneg', 'Irregular.FilterChain.price_nonneg', 'Irregular.FilterChain.cost_bound', 'Irregular.FilterChain.profile_eq', 'Irregular.FilterChain.profile_bound', 'Irregular.Incoming.slice', 'Irregular.FilterBlock.frozen_bound', 'Irregular.FilterBlock.advance_bound', 'Irregular.truncation_inequality', 'Irregular.filter_limit', 'Irregular.FilterBlock.measurable_spread', 'Irregular.FilterBlock.measurable_change', 'Irregular.FilterBlock.measurable_initial', 'Irregular.FilterBlock.measurable_online', 'Irregular.FilterBlock.measurable_level', 'Irregular.FilterBlock.measurable_delta', 'Irregular.FilterBlock.result_measurable', 'Irregular.first_cost', 'Irregular.first_delta_bound', 'Irregular.fresh_nonneg', 'Irregular.fresh_measurable', 'Irregular.fresh_square_eq', 'Irregular.fresh_letter_average', 'Irregular.finite_readout', 'Irregular.fresh_readout', 'Irregular.harmonic_pointwise', 'Irregular.harmonic_energy', 'Irregular.channel_fresh_bound', 'Irregular.history_energy', 'Irregular.FilterChain.coord_measurable', 'Irregular.FilterChain.traced_zero', 'Irregular.FilterChain.traced_step', 'Irregular.FilterChain.traced_test', 'Irregular.FilterChain.Reports.history_law', 'Irregular.history_transfer', 'Irregular.innovation_summable', 'Irregular.innovation_tail', 'Irregular.innovation_partial', 'Irregular.integrate_square', 'Irregular.refresh_square', 'Irregular.finiteSideEvent_ring', 'Irregular.finiteSideEvent_generate', 'Irregular.joint_cylinder_variation', 'Irregular.joint_suffix_ac', 'Irregular.joint_filter_limit', 'Irregular.measurable_sideDrop', 'Irregular.measurable_jointSat', 'Irregular.jointSat_suffix', 'Irregular.jointSat_null', 'Irregular.square_measurable', 'Irregular.kernel_energy', 'Irregular.intervalWave_label', 'Irregular.partition_length', 'Irregular.label_likelihood_measurable', 'Irregular.label_oscillation', 'Irregular.latent_likelihood', 'Irregular.latent_tilt', 'Irregular.letter_average', 'Irregular.letter_cancel', 'Irregular.letter_cancel_eq', 'Irregular.letter_tilt', 'Irregular.linear_block', 'Irregular.linear_block_sharp', 'Irregular.linear_class', 'Irregular.FilterChain.jointLive_measurable', 'Irregular.FilterChain.jointLive_prefix', 'Irregular.logDensity_measurable', 'Irregular.logDensity_integrable', 'Irregular.logDensity_bounds', 'Irregular.log_bin_mass', 'Irregular.log_density', 'Irregular.log_bins_disjoint', 'Irregular.log_bins_pairwise', 'Irregular.log_response', 'Irregular.log_input_energy', 'Irregular.log_oscillation', 'Irregular.measurableSet_finiteChangeSat', 'Irregular.measurable_legal', 'Irregular.legal_sat_null', 'Irregular.finiteChangeSat_suffix', 'Irregular.cylinder_variation', 'Irregular.masked_suffix_ac', 'Irregular.change_measurable', 'Irregular.change_bound', 'Irregular.FilterChain.cost_succ', 'Irregular.FilterChain.delta_bound', 'Irregular.FilterChain.mass_identification', 'Irregular.scaled_band', 'Irregular.mode_energy', 'Irregular.FilterChain.observable_comparison', 'Irregular.FilterChain.Reports.suffix_bound', 'Irregular.letter_one_copy', 'Irregular.one_copy_energy', 'Irregular.ClassPath.online_past', 'Irregular.ClassPath.online_pos', 'Irregular.ClassPath.online_int', 'Irregular.ClassPath.output_level', 'Irregular.ClassPath.level_update', 'Irregular.FilterChain.opening_measurable', 'Irregular.FilterChain.opening_bound', 'Irregular.FilterChain.overhead', 'Irregular.swap_second', 'Irregular.pair_refresh', 'Irregular.BTest.pull', 'Irregular.pair_reset', 'Irregular.reroll_preserves', 'Irregular.reroll_int', 'Irregular.FiniteMass.section_int', 'Irregular.pair_product_int', 'Irregular.pair_value_int', 'Irregular.BTest.mul', 'Irregular.periodic_energy', 'Irregular.log_signal_int', 'Irregular.resample_letter', 'Irregular.resample_integral', 'Irregular.prefix_cancel', 'Irregular.product_block', 'Irregular.channel_measurable', 'Irregular.channel_event', 'Irregular.log_test', 'Irregular.test_suffix', 'Irregular.test_likelihood', 'Irregular.FilterChain.covers_range', 'Irregular.FilterChain.profile_zero', 'Irregular.FilterChain.profile_outside', 'Irregular.FilterChain.profile_mass', 'Irregular.FilterChain.terminal_mass', 'Irregular.random_spread', 'Irregular.FilterChain.incoming_int', 'Irregular.FilterChain.raw_int', 'Irregular.FilterChain.letter_int', 'Irregular.FilterChain.raw_sum', 'Irregular.FilterChain.raw_nonneg', 'Irregular.FilterChain.raw_step', 'Irregular.FilterChain.raw_first', 'Irregular.read_square', 'Irregular.read_measurable', 'Irregular.reading_nonnull', 'Irregular.reading_unit', 'Irregular.spread_mass', 'Irregular.centered_mass', 'Irregular.real_innovation', 'Irregular.FilterChain.record_bound', 'Irregular.report_integral', 'Irregular.report_average', 'Irregular.FilterChain.outgoing_past', 'Irregular.FilterChain.Reports.selected_observed', 'Irregular.FilterChain.Reports.gate_observed', 'Irregular.FilterChain.Reports.pair_step', 'Irregular.FilterChain.Reports.pull_observed', 'Irregular.FilterChain.Reports.mul_observed', 'Irregular.reset_contraction', 'Irregular.reset_identity', 'Irregular.reset_jensen', 'Irregular.unit_phase', 'Irregular.unit_phase_coeff', 'Irregular.unit_formula', 'Irregular.wave_cont', 'Irregular.wave_periodic', 'Irregular.wave_L2', 'Irregular.wave_coeff', 'Irregular.residual_coeff', 'Irregular.unit_parseval', 'Irregular.residual_energy', 'Irregular.active_ne', 'Irregular.integer_boxes', 'Irregular.unit_L2_limit', 'Irregular.response_fatou', 'Irregular.FilterChain.Reports.retained_identity', 'Irregular.FilterChain.index_unique', 'Irregular.FilterChain.index_next', 'Irregular.FilterChain.retained_recursion', 'Irregular.FilterChain.retention_step', 'Irregular.phase_norm', 'Irregular.phase_coeff', 'Irregular.modulated_L2', 'Irregular.sampled_energy', 'Irregular.scalarResponse_dummy', 'Irregular.scalar_oscillation', 'Irregular.scalar_innovation_full', 'Irregular.scalar_innovation', 'Irregular.FilterChain.section_energy', 'Irregular.FilterChain.Seed.start_mass', 'Irregular.FilterChain.eventLift_measurable', 'Irregular.FilterChain.Reports.seed_identity', 'Irregular.FilterChain.Seed.opening_int', 'Irregular.Report.kernel_joint', 'Irregular.seed_reset', 'Irregular.seed_probability', 'Irregular.seed_record', 'Irregular.seed_tilt', 'Irregular.shifted_square', 'Irregular.shifted_energy', 'Irregular.split_words', 'Irregular.extend_snoc', 'Irregular.spread_test', 'Irregular.spread_crude', 'Irregular.spread_transition', 'Irregular.spread_int', 'Irregular.spread_change_int', 'Irregular.spread_telescoping', 'Irregular.spread_square_bound', 'Irregular.start_bound', 'Irregular.startup', 'Irregular.step_memLp', 'Irregular.step_fourier_estimate', 'Irregular.step_fourier_bound', 'Irregular.step_fourier_zero', 'Irregular.stream_block', 'Irregular.stream_bound', 'Irregular.stream_identity', 'Irregular.completed_representative', 'Irregular.tail_trivial_of_ac', 'Irregular.masked_tail_zero_one', 'Irregular.terminal_measurable', 'Irregular.terminal_congr', 'Irregular.FilterChain.historyTerm_zero', 'Irregular.FilterChain.weightedTotal_eq', 'Irregular.FilterChain.historyTerm_measurable', 'Irregular.FilterChain.costEnvelope_nonneg', 'Irregular.FilterChain.historyTerm_bound', 'Irregular.FilterChain.total_bound', 'Irregular.FilterChain.weighted_eq', 'Irregular.FilterChain.raw_joint', 'Irregular.FilterChain.raw_support', 'Irregular.FilterChain.raw_past', 'Irregular.FilterChain.raw_spread_int', 'Irregular.FilterChain.extend_profile', 'Irregular.FilterChain.total_transition', 'Irregular.FilterChain.pair_gate', 'Irregular.FilterChain.retained_sum', 'Irregular.FilterChain.Reports.history_event', 'Irregular.FilterChain.selected_value', 'Irregular.FilterChain.safe_replace', 'Irregular.FilterChain.traced_live', 'Irregular.FilterChain.traced_sum', 'Irregular.double_refresh', 'Irregular.refresh_right', 'Irregular.triple_refresh', 'Irregular.FilterChain.gate_zero', 'Irregular.FilterChain.gate_zero_factor', 'Irregular.FilterChain.gate_eq', 'Irregular.FilterChain.budget_cost', 'Irregular.FilterChain.budget_series', 'Irregular.FilterChain.restart_limit', 'Irregular.oscillatory_energy', 'Irregular.wave_response', 'Irregular.response_limit', 'Irregular.response_bound']):
    raise SystemExit("Incorrect set of public results")
with tempfile.TemporaryDirectory() as work:
    p = Path(work)
    env = dict(os.environ,LEAN_PATH=str(p)+os.pathsep+paths,LEAN_NUM_THREADS="6")
    def run(*cmd):
        print("Running",*cmd,flush=True)
        start = monotonic()
        job = subprocess.run([str(tools/cmd[0])+(".exe" if os.name=="nt" else ""),*cmd[1:]],
            cwd=p, env=env, encoding="utf-8", errors="replace", stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=="nt" else 0)
        if job.stdout.strip():
            print(job.stdout.strip(),flush=True)
        if job.returncode:
            raise SystemExit("Failure in "+str(cmd))
        print("Completed",cmd[-1],"in",round(monotonic()-start,1),"seconds",flush=True)
        return job.stdout
    def build(m):
        return run("lean","-j3","-DwarningAsError=true","-o",m+".olean",m+".lean")
    for m,b in sources.items():
        f = m+".lean"
        if re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b",b.decode()):
            raise SystemExit("Review prohibited token in "+f)
        (p/f).write_bytes(b)
        print(hashlib.sha256(b).hexdigest(),f,flush=True)
    done, jobs, todo = {}, {}, set(sources)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while todo or jobs:
            ready = [m for m in sorted(todo) if imports[m] <= done.keys()]
            for m in ready[:args.jobs-len(jobs)]:
                jobs[pool.submit(build,m)] = m
                todo.remove(m)
            if not jobs:
                raise SystemExit("Circular imports")
            for job in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                done[jobs.pop(job)] = job.result()
    reports = {}
    out = done["Audit"]
    for name,deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out):
        reports[name] = {d.strip() for d in deps.split(",") if d.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms",out):
        reports[name] = set()
    if names != reports.keys():
        raise SystemExit("Axiom report mismatch "+repr(names ^ reports.keys()))
    for name,deps in reports.items():
        if not deps <= allowed:
            raise SystemExit("Unexpected axiom for "+name+" "+repr(deps))
    print("Axiom checks passed for",len(names),"public theorems.",flush=True)
    if args.fresh:
        run("leanchecker","-v","--fresh","Audit")
    else:
        def check(m):
            return run("leanchecker","-v",m)
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            checked = list(pool.map(check,sorted(done)))
        print("Checked",len(checked),"modules individually.",flush=True)
    if sources != {f.stem: f.read_bytes() for f in sorted(root.glob("*.lean"))}:
        raise SystemExit("Sources changed during replay")
    print("Kernel replay passed.",flush=True)
