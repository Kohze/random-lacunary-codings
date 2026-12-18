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
def public_names(d):
    ns=[]
    for line in d.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end "):
            assert ns.pop()==line.split()[1]
        elif line.startswith(("theorem ","lemma ")):
            yield ".".join(ns+[line.split()[1]])
    assert not ns
names = {n for b in sources.values() for n in public_names(b.decode())}
if names != set(['Lacunary.BarrierSegment.lipschitz', 'Lacunary.BarrierSegment.oscillation', 'Lacunary.BarrierSegment.sample_modulus', 'Lacunary.BarrierSegment.slope_nonneg', 'Lacunary.CycleWindow.integer_net', 'Lacunary.CycleWindow.outer_implies_walk', 'Lacunary.CycleWindow.walk_implies_inner', 'Lacunary.StandardWalk.drift', 'Lacunary.StandardWalk.increment', 'Lacunary.StandardWalk.initial', 'Lacunary.StandardWalk.moment', 'Lacunary.StandardWalk.scaled_state', 'Lacunary.WindowData.ap', 'Lacunary.WindowData.apos', 'Lacunary.WindowData.calibrated', 'Lacunary.WindowData.certificate', 'Lacunary.WindowData.height', 'Lacunary.WindowData.logp', 'Lacunary.WindowData.lp', 'Lacunary.WindowData.squeeze', 'Lacunary.WindowData.sub', 'Lacunary.WindowData.total_bound', 'Lacunary.WindowData.tp', 'Lacunary.avoidBoundary_measurable', 'Lacunary.avoidance_relative_error', 'Lacunary.bounded_step_mgf', 'Lacunary.bounded_walk_tail', 'Lacunary.bounded_walk_tail_abs', 'Lacunary.calibrate_height', 'Lacunary.cycle_product_bounds', 'Lacunary.discreteLoss_limit', 'Lacunary.eventual_small_jump', 'Lacunary.exit_integral', 'Lacunary.expected_generator_error', 'Lacunary.generator_segment', 'Lacunary.generator_taylor', 'Lacunary.height_normalize', 'Lacunary.jump_le', 'Lacunary.jump_square', 'Lacunary.jump_unit', 'Lacunary.killed_walk_bounds', 'Lacunary.lemma18', 'Lacunary.lemma18_direct', 'Lacunary.lemma18_scales', 'Lacunary.local_generator_error', 'Lacunary.local_generator_error_weighted', 'Lacunary.loss_eventually', 'Lacunary.loss_lower_limit', 'Lacunary.loss_upper_limit', 'Lacunary.ouBarrier_bound', 'Lacunary.ouBarrier_lower', 'Lacunary.ouMean_pos', 'Lacunary.ouPassage_equation', 'Lacunary.ouPassage_sum', 'Lacunary.ouPotential_abs', 'Lacunary.ouPotential_d1', 'Lacunary.ouPotential_d2', 'Lacunary.ouPotential_d3', 'Lacunary.ouPotential_density', 'Lacunary.ouPotential_deriv', 'Lacunary.ouPotential_derivatives', 'Lacunary.ouPotential_equation', 'Lacunary.ouPotential_error', 'Lacunary.ouPotential_integrable', 'Lacunary.ouPotential_moment', 'Lacunary.ouPotential_mono', 'Lacunary.ouPotential_mono_d1', 'Lacunary.ouPotential_mono_d2', 'Lacunary.ouPotential_negative', 'Lacunary.ouPotential_third', 'Lacunary.ouPotential_zero', 'Lacunary.ouScale_bound', 'Lacunary.ouScale_derivative', 'Lacunary.ouScale_equation', 'Lacunary.ouScale_pos', 'Lacunary.ouScale_reciprocal', 'Lacunary.ouTail_bound', 'Lacunary.potential_cost_limit', 'Lacunary.potential_mass_reflection', 'Lacunary.rounded_order', 'Lacunary.schedule_bounds', 'Lacunary.shiftDensity_diff_mono', 'Lacunary.shiftDensity_integrable', 'Lacunary.shiftDensity_integral', 'Lacunary.shiftDensity_mono', 'Lacunary.standardize_scales', 'Lacunary.stopped_product', 'Lacunary.stopped_propagate', 'Lacunary.stopped_step', 'Lacunary.sum_loss', 'Lacunary.surviving_indep', 'Lacunary.surviving_measurable', 'Lacunary.surviving_succ', 'Lacunary.tick_lipschitz', 'Lacunary.tick_log_mem', 'Lacunary.tick_quadrature', 'Lacunary.tick_quadrature_local', 'Lacunary.tick_step', 'Lacunary.tick_sum_le', 'Lacunary.tilted_product', 'Lacunary.tilted_survival', 'Lacunary.uniform_windows', 'Lacunary.walkState_bound', 'Lacunary.walkState_measurable', 'Lacunary.walkState_update', 'Lacunary.walk_event_mass', 'Lacunary.walk_product', 'Lacunary.walk_second_moment', 'Lacunary.windowIntegral_eq', 'Lacunary.window_nonneg']):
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
