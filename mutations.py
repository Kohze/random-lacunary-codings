"""Run in the package root after configuring Lean as in README.md.
No source in lean/ is modified. Each deliberately false statement must fail
inside the proof with exactly the same Lean invocation as its passing control.
"""
from pathlib import Path
import argparse, concurrent.futures, re, subprocess, tempfile
root = Path(__file__).resolve().parent
ap = argparse.ArgumentParser()
ap.add_argument("--mathlib", type=Path, help="Prebuilt checkout at pinned revision")
args = ap.parse_args()
wd = args.mathlib.resolve() if args.mathlib else root / "lean"
package = wd if args.mathlib else wd / ".lake/packages/mathlib"
rev = subprocess.check_output(["git","rev-parse","HEAD"], cwd=package, text=True).strip()
if rev != "d13f23b723b8a846827a245b89c10fc7d3f11612":
    raise RuntimeError("Unexpected Mathlib revision")
if "version 4.34.1" not in subprocess.check_output(["lake","env","lean","--version"],cwd=wd,text=True):
    raise RuntimeError("Unexpected Lean version")

cases = [
    ("Support","posterior_ball_bound","∀ᵐ y ∂μ, y ∈ K","∀ᵐ y ∂μ, y ∈ (Set.univ : Set ℝ)"),
    ("Support","assigned_affinity","√(q i / p i)","√(max (q i) (p i) / p i)"),
    ("Support","enlarged_contraction","η*(1-lam)/2)","η*(1-lam))"),
    ("CycleError","avoidance_relative_error","- ε * exp Q ≤ P","- ε ≤ P"),
    ("RotationCutoff","rotation_cutoff","(hd : Antitone w)","(hd : Monotone w)"),
]

def run(case):
    module, name, old, new = case
    src = (root / "lean" / (module+".lean")).read_text(encoding="utf-8")
    if name:
        start = src.index("theorem "+name+" ")
        proof = src.index(":= by",start)
        end = src.find("\n/--",proof)
        if end == -1:
            end = len(src)
        if src[start:proof].count(old) != 1:
            raise RuntimeError("Ambiguous mutation "+name)
        src = src[:start]+src[start:proof].replace(old,new)+src[proof:]
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / (module+".lean")
        path.write_text(src,encoding="utf-8")
        c = subprocess.run(["lake","env","lean","-j2","-DwarningAsError=true",str(path)],
                 cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        if not name:
            if c.returncode:
                raise RuntimeError(c.stdout)
            return "Accepted unchanged " + module
        errors = [int(x) for x in re.findall(r"\.lean:(\d+):\d+: error:", c.stdout)]
        if c.returncode != 1 or not errors or min(errors) <= src[:proof].count("\n")+1 or max(errors) > src[:end].count("\n")+1:
            raise RuntimeError(name+" failed outside its proof or was accepted\n"+c.stdout)
        return "Rejected altered " + name + " inside the proof"

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    controls = [(m,None,None,None) for m in sorted(set(x[0] for x in cases))]
    for answer in pool.map(run,controls+cases):
        print(answer,flush=True)
