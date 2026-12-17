"""Verify distributed files and report cross-checks using only Python.
This is a consistency check. It does not execute Lean or authenticate authorship.
"""
from pathlib import Path
import hashlib, re
root = Path(__file__).resolve().parent

def require(condition, msg):
    if not condition:
        raise SystemExit(msg)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return path.read_text(encoding="utf-8-sig")

entries = {}
for row in read(root/"SHA256SUMS").splitlines():
    sha, rel = row.split("  ",1)
    f = (root/rel).resolve()
    require(root in f.parents and f.is_file() and rel not in entries, "Invalid entry " + rel)
    require(digest(f)==sha, "Checksum mismatch " + rel)
    entries[rel]=sha
print("Matched", len(entries), "distributed file checksums")
l=root/"lean"
log=read(l/"verification.txt")
files=list(l.glob("*.lean"))
require(len(files)==23,"Unexpected module count")
for f in files:
    require(entries["lean/"+f.name]+" "+f.name in log.splitlines(), "Unrecorded file " + f.name)
audit=set(re.findall(r"#print axioms Lacunary\.([\w.]+)",read(l/"Audit.lean")))
reports=re.findall(r"'Lacunary\.([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",log)
require(len(audit)==63 and len(reports)==63 and {n for n,_ in reports}==audit,"Axiom report mismatch")
for n,deps in reports:
    require({x.strip() for x in deps.split(",")} <= {"propext","Classical.choice","Quot.sound"}, n)
require("replaying Audit with --fresh" in log and log.rstrip().endswith("Kernel replay passed."),"Replay incomplete")
print("Transcript matches 23 Lean files and 63 public axiom reports")
lines=read(root/"review-log.txt").splitlines()
traceline=next(i for i,row in enumerate(lines) if row.startswith("lemma18_conditional "))
c=set(lines[traceline+1].split())
require(len(c)==54 and "lemma18_conditional" in c,"Trace count mismatch")
require(c<=audit and set(lines[traceline+3].split()[3:])==audit-c,"Trace inventory mismatch")
neg={s.split()[1] for s in lines if s.startswith("Rejected ") and s.endswith(" inside its proof")}
require(neg=={"ouScale_bound","cycle_count_iff","halfway_scale","avoidance_relative_error","cycle_clock_bound","outer_implies_walk"},"Negative test inventory mismatch")
require("Control kernel replay passed." in lines and all("Passed "+m in lines for m in ["BoundaryControls","QuadratureControl","CutoffControl"]), "Incomplete control transcript")
controls=set(re.findall(r"^theorem (\w+)",read(root/"BoundaryControls.lean"),re.M))
require(len(controls)==6 and controls==set(re.findall(r"'BoundaryControls\.(\w+)' depends on axioms:","\n".join(lines))),"Control axiom reports")
table=read(root/"DEPENDENCIES.md")
rows=re.findall(r"^\| \[\x60([\w.]+)\x60\]\(lean/(\w+\.lean)#L(\d+)\) \| (.) \|",table,re.M)
require(len(rows)==63 and {row[0] for row in rows}==audit,"Dependency table inventory mismatch")
for name,source,lineno,cc in rows:
    require((cc=="✓")== (name in c), "Trace mismatch " + name)
    require(re.match(r"^(theorem|lemma) "+name.split(".")[-1]+r"\b",read(l/source).splitlines()[int(lineno)-1]), "Wrong link " + name)
print("Matched main proof trace, 63 source locations and six negative tests and controls")
for f in root.glob("*.md"):
    for ref in re.findall(r"\]\(([^)]*)\)",read(f)):
        require(ref.split("#")[0] in entries,"Missing link "+ref)
print("Checked local links. Run lean/replay.py and review.py to reproduce Lean checks.")
