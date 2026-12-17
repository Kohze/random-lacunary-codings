"""Recompile isolated sources, audit every exported theorem and run leanchecker."""
from pathlib import Path
import argparse, concurrent.futures, hashlib, os, re, subprocess, sys, tempfile
from time import monotonic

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
names = {"Lacunary."+s for b in sources.values() for s in
         re.findall(r"^(?:theorem|lemma) ([^\s(:{]+)", b.decode(), re.M)}
if names != set(['Lacunary.ac_invariant_zero_one', 'Lacunary.ac_of_suffix_bound', 'Lacunary.ac_of_suffix_tv', 'Lacunary.assigned_affinity', 'Lacunary.avoidance_relative_error', 'Lacunary.conditional_decoder', 'Lacunary.critical_integrability', 'Lacunary.cycle_product_bounds', 'Lacunary.cylinder_variation', 'Lacunary.divergent_residue', 'Lacunary.endpoint_joint', 'Lacunary.enlarged_contraction', 'Lacunary.epoch_grid_iff', 'Lacunary.epoch_integral_iff', 'Lacunary.eventually_all_windows', 'Lacunary.finiteChangeSat_null', 'Lacunary.finiteChangeSat_suffix', 'Lacunary.finiteChange_ac', 'Lacunary.finiteChange_singular', 'Lacunary.finite_likelihood_variation', 'Lacunary.fixed_bin_recovery', 'Lacunary.freeze_amplitudes', 'Lacunary.grid_gaussian_bounds', 'Lacunary.harmonic_mean', 'Lacunary.harris_lower', 'Lacunary.hazard_shift_bounds', 'Lacunary.horizon_early', 'Lacunary.horizon_exclusion', 'Lacunary.horizon_separated', 'Lacunary.independent_block_events', 'Lacunary.independent_residue_epochs', 'Lacunary.infinitely_many_epochs', 'Lacunary.infinitely_many_residue_epochs', 'Lacunary.integral_convergence_branch', 'Lacunary.integral_divergence_branch', 'Lacunary.invariant_mem_tail', 'Lacunary.invariant_zero_one', 'Lacunary.inverse_budget_limit', 'Lacunary.late_crossings_at_parameters', 'Lacunary.logWindow_derivative', 'Lacunary.logWindow_grid_iff', 'Lacunary.logWindow_oscillation', 'Lacunary.marked_likelihood_cap', 'Lacunary.measurableSet_finiteChangeSat', 'Lacunary.mem_tail_iff_invariant', 'Lacunary.mixture_ac', 'Lacunary.modulation_mean', 'Lacunary.oscillatory_test', 'Lacunary.overlap_hazard_lower', 'Lacunary.overlap_upper', 'Lacunary.overlapping_windows', 'Lacunary.passing_borel', 'Lacunary.passing_invariant', 'Lacunary.perturbed_grid_gaussian_bounds', 'Lacunary.posterior_ball_bound', 'Lacunary.precision_ac_at_bins', 'Lacunary.precision_convergence', 'Lacunary.precision_divergence', 'Lacunary.rare_failures', 'Lacunary.recovery_from_two_tests', 'Lacunary.relative_survival_limit', 'Lacunary.rotation_cutoff', 'Lacunary.short_hazard_lower', 'Lacunary.single_hazard_upper', 'Lacunary.singular_candidate_record', 'Lacunary.singular_from_tests', 'Lacunary.stopped_likelihood_bound', 'Lacunary.stopped_likelihood_le', 'Lacunary.stopped_likelihood_restoration', 'Lacunary.suffix_limit_from_cap', 'Lacunary.suffix_tv_of_ac', 'Lacunary.summable_probabilities', 'Lacunary.survival_lower', 'Lacunary.survival_upper', 'Lacunary.tail_decoder', 'Lacunary.tail_of_eventual_code', 'Lacunary.tail_sections_factor', 'Lacunary.uniform_survival_bounds', 'Lacunary.windowMean_continuous', 'Lacunary.windowMean_error']):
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
        run("leanchecker","-v",*done.keys())
    if sources != {f.stem: f.read_bytes() for f in sorted(root.glob("*.lean"))}:
        raise SystemExit("Sources changed during replay")
    print("Kernel replay passed.",flush=True)
