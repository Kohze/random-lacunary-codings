"""Recompile the dependency graph in a temporary directory, trace the main
proof term and check that six false variants fail inside their proofs.
Run from an extracted package after following the README. No file in lean/
is modified. --mathlib points to a prebuilt checkout of the pinned revision.
"""
from pathlib import Path
import argparse, concurrent.futures, hashlib, os, re, subprocess, sys, tempfile
root = Path(__file__).resolve().parent
src = root / "lean"
ap = argparse.ArgumentParser()
ap.add_argument("--mathlib",type=Path)
ap.add_argument("--jobs",type=int,default=3)
args = ap.parse_args()
wd = args.mathlib.resolve() if args.mathlib else src
package = wd if args.mathlib else wd/".lake/packages/mathlib"
rev = subprocess.check_output(["git","rev-parse","HEAD"],cwd=package,text=True).strip()
if rev != "d13f23b723b8a846827a245b89c10fc7d3f11612":
    raise RuntimeError("Incorrect Mathlib revision")
def lake(*cmd):
    return subprocess.check_output(["lake","env",*cmd],cwd=wd,encoding="utf-8").strip()
if "version 4.34.1" not in lake("lean","--version"):
    raise RuntimeError("Incorrect Lean version")
exe = Path(lake("lean","--print-prefix"))/"bin"/("lean.exe" if os.name=="nt" else "lean")
lp = lake(sys.executable,"-c",'import os;print(os.environ["LEAN_PATH"])')
lp = os.pathsep.join(str((wd/part).resolve()) for part in lp.split(os.pathsep) if part)
sources = {f.stem:f.read_bytes() for f in src.glob("*.lean")}
log = (src/"verification.txt").read_text(encoding="utf-8")
for k,b in sources.items():
    if hashlib.sha256(b).hexdigest()+" "+k+".lean" not in log:
        raise RuntimeError("Changed source "+k)
names = set(re.findall(r"#print axioms Lacunary\.([\w.]+)",sources["Audit"].decode()))
cases = [
    ("ScaleIntegral","ouScale_bound","u * ouScale u /","ouScale u /"),
    ("CycleCutoffs","cycle_count_iff","i < cycleCount","i ≤ cycleCount"),
    ("InitialLeg","halfway_scale","3*u^2/8","u^2"),
    ("CycleError","avoidance_relative_error","exp E + ε * exp Q","exp E + ε"),
    ("CycleClock","cycle_clock_bound","(∫ ω, D ω ∂μ) / d + ",""),
    ("CyclePaths","outer_implies_walk","hd : G.initial t X","hd : True")
]
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    env=dict(os.environ,LEAN_PATH=str(p)+os.pathsep+lp,LEAN_NUM_THREADS="3")
    for m,b in sources.items():
        (p/(m+".lean")).write_bytes(b)
    def run(m):
        return subprocess.run([exe,"-j2","-DwarningAsError=true","-o",m+".olean",m+".lean"],
          cwd=p,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
    def positive(m):
        r=run(m)
        if r.returncode: raise RuntimeError(r.stdout)
        return r.stdout
    def negative(args):
        m,name,old,new=args
        s=sources[m].decode()
        i=s.index("theorem "+name+" ")
        proof=s.index(":= by",i)
        if s[i:proof].count(old)!=1: raise RuntimeError("Bad mutation: "+name)
        alt=s[:i]+s[i:proof].replace(old,new)+s[proof:]
        # Keep the entire original theorem proof and omit following declarations.
        end=re.search(r"(?m)^(?:/--|variable |private |theorem |end (?:Lacunary|CycleWindow))",alt[proof:])
        if not end: raise RuntimeError("Could not isolate "+name)
        alt=alt[:proof+end.start()]+("\nend CycleWindow" if m=="CyclePaths" else "")+"\nend Lacunary\n"
        (p/("False"+m+".lean")).write_text(alt,encoding="utf-8")
        r=run("False"+m)
        errors=[int(x) for x in re.findall(r"\.lean:(\d+):\d+: error:",r.stdout)]
        if r.returncode!=1 or not errors or min(errors)<=alt[:proof].count("\n")+1 or max(errors)>=len(alt.splitlines()):
            raise RuntimeError(name+" was accepted or failed outside its proof\n"+r.stdout)
        return "Rejected "+name+" inside its proof"
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        todo=set(sources)
        jobs={}
        done=set()
        deps={k:set(re.findall(r"^import (\w+)",b.decode(),re.M)) & sources.keys() for k,b in sources.items()}
        while todo or jobs:
            for m in sorted(k for k in todo if deps[k]<=done)[:args.jobs-len(jobs)]:
                jobs[pool.submit(positive,m)]=m
                todo.remove(m)
            if not jobs: raise RuntimeError("Import cycle")
            for j in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                j.result()
                done.add(jobs.pop(j))
        print("Unchanged modules compiled:",len(done),flush=True)
        for test in ("CutoffControl","QuadratureControl","BoundaryControls"):
            (p/(test+".lean")).write_bytes((root/(test+".lean")).read_bytes())
            resp=positive(test)
            if test=="BoundaryControls":
                ax=re.findall(r"'BoundaryControls\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",resp)
                if len(ax)!=6 or any(set(x.strip() for x in line.split(","))-{"propext","Classical.choice","Quot.sound"} for _,line in ax):
                    raise RuntimeError(resp)
                print(resp.strip(),flush=True)
            print("Passed",test,flush=True)
        ck=exe.with_name("leanchecker.exe" if os.name=="nt" else "leanchecker")
        subprocess.run([ck,"-v","BoundaryControls","CutoffControl","QuadratureControl"],cwd=p,env=env,check=True)
        print("Control kernel replay passed.",flush=True)
        (p/"Trace.lean").write_bytes((root/"Trace.lean").read_bytes())
        out=positive("Trace")
        edges = re.findall(r"^EDGE Lacunary\.(\w+) Lacunary\.([\w.]+)$",out,re.M)
        used=set()
        for branch in ["lemma18_conditional"]:
            part={n for r,n in edges if r==branch} & names
            if branch not in part or len(part)<2: raise RuntimeError(out)
            used.update(part)
            print(branch,len(part),"including the root")
            print(" ".join(sorted(part)))
        print("Unique public declarations reached",len(used),"of",len(names))
        print("Outside main trace:", " ".join(sorted(names-used)),flush=True)
        for r in pool.map(negative,cases):
            print(r,flush=True)
