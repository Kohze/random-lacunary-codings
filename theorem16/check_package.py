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
require(len(files)==34,"Unexpected module count")
for f in files:
    require(entries["lean/"+f.name]+" "+f.name in log.splitlines(), "Unrecorded file " + f.name)
audit=set(re.findall(r"#print axioms Lacunary\.(\w+)",read(l/"Audit.lean")))
reports=re.findall(r"'Lacunary\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",log)
require(len(audit)==80 and len(reports)==80 and {n for n,_ in reports}==audit,"Axiom report mismatch")
for n,deps in reports:
    require({x.strip() for x in deps.split(",")} <= {"propext","Classical.choice","Quot.sound"}, n)
require("replaying Audit with --fresh" in log and log.rstrip().endswith("Kernel replay passed."),"Replay incomplete")
print("Transcript matches 34 Lean files and 80 public axiom reports")
lines=read(root/"review-log.txt").splitlines()
c,d=(set(lines[i].split()) for i in [2,4])
require((len(c),len(d),len(c&d),len(c|d))==(30,32,8,54),"Trace count mismatch")
require(c|d<=audit and set(lines[6].split()[3:])==audit-(c|d),"Trace inventory mismatch")
neg={s.split()[1] for s in lines if s.startswith("Rejected ") and s.endswith(" inside its proof")}
require(neg=={"finiteChange_ac","stopped_likelihood_bound","overlap_upper","divergent_residue","conditional_decoder"},"Negative test inventory mismatch")
table=read(root/"DEPENDENCIES.md")
rows=re.findall(r"^\| \[`(\w+)`\]\(lean/(\w+\.lean)#L(\d+)\) \| (.) \| (.) \|",table,re.M)
require(len(rows)==80 and {row[0] for row in rows}==audit,"Dependency table inventory mismatch")
for name,source,lineno,cc,dd in rows:
    require((cc=="✓")== (name in c) and (dd=="✓")== (name in d), "Trace mismatch " + name)
    require(re.match(r"^(theorem|lemma) "+name+r"\b",read(l/source).splitlines()[int(lineno)-1]), "Wrong link " + name)
print("Matched both proof traces, 80 source locations and five negative tests")
for f in root.glob("*.md"):
    for ref in re.findall(r"\]\(([^)]*)\)",read(f)):
        require(ref.split("#")[0] in entries,"Missing link "+ref)
print("Checked local links. Run lean/replay.py and review.py to reproduce Lean checks.")
