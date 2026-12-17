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
if names != set(['Lacunary.BarrierSegment.lipschitz', 'Lacunary.BarrierSegment.oscillation', 'Lacunary.BarrierSegment.sample_modulus', 'Lacunary.BarrierSegment.slope_nonneg', 'Lacunary.CycleExperiment.pass_product', 'Lacunary.CycleExperiment.sandwich', 'Lacunary.CycleExperiment.walkEvent_measurable', 'Lacunary.CycleWindow.cutoff_hazard', 'Lacunary.CycleWindow.integer_net', 'Lacunary.CycleWindow.outer_implies_walk', 'Lacunary.CycleWindow.walk_implies_inner', 'Lacunary.WalkTest.comparison', 'Lacunary.WalkTest.event_eq', 'Lacunary.WalkTest.event_measurable', 'Lacunary.WindowSchedule.bound_nonneg', 'Lacunary.WindowSchedule.rel_nonneg', 'Lacunary.WindowSchedule.site_range', 'Lacunary.WindowSchedule.weight_bounds', 'Lacunary.WindowSchedule.weight_sum', 'Lacunary.accumulated_hazard', 'Lacunary.avoidBoundary_measurable', 'Lacunary.avoidance_relative_error', 'Lacunary.centered_maximal_bound', 'Lacunary.clock_charge', 'Lacunary.conditional_moving_boundary', 'Lacunary.cycle_clock_bound', 'Lacunary.cycle_count_iff', 'Lacunary.cycle_cutoff_bounds', 'Lacunary.cycle_product_bounds', 'Lacunary.dyadic_normalization', 'Lacunary.dyadic_walk_bound', 'Lacunary.dyadic_walk_tail', 'Lacunary.embedded_walk_tail', 'Lacunary.finite_walk_bounds', 'Lacunary.halfway_scale', 'Lacunary.hazard_quadrature', 'Lacunary.hazard_quadrature_of_deriv', 'Lacunary.initial_leg_bound', 'Lacunary.lemma18_conditional', 'Lacunary.moving_boundary_bounds', 'Lacunary.moving_boundary_rate', 'Lacunary.one_cycle_error', 'Lacunary.one_cycle_upper', 'Lacunary.ouBarrier_bound', 'Lacunary.ouBarrier_lower', 'Lacunary.ouMean_pos', 'Lacunary.ouPassage_equation', 'Lacunary.ouPassage_sum', 'Lacunary.ouScale_bound', 'Lacunary.ouScale_derivative', 'Lacunary.ouScale_equation', 'Lacunary.ouScale_pos', 'Lacunary.ouScale_reciprocal', 'Lacunary.ouTail_bound', 'Lacunary.path_charge', 'Lacunary.small_cycle_squares', 'Lacunary.total_charge', 'Lacunary.two_cutoff_intensity', 'Lacunary.uniform_moving_rate', 'Lacunary.walk_coupling_charge', 'Lacunary.walk_transfer', 'Lacunary.walk_window_estimate', 'Lacunary.windowRate_zero']):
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
