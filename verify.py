"""Check the public release with Python 3.10+ and the standard library."""
from pathlib import Path
import hashlib, re, subprocess, sys

root=Path(__file__).resolve().parent
def check(ok,message):
    if not ok:
        raise SystemExit(message)
def read(f):
    return f.read_text(encoding="utf-8")
def run(folder,script):
    return subprocess.check_output([sys.executable,"-B",script],cwd=folder,encoding="utf8")
files={}
for row in read(root/"SHA256SUMS").splitlines():
    sha,name=row.split("  ",1)
    path=(root/name).resolve()
    check(root in path.parents and path.is_file() and name not in files,name)
    check(hashlib.sha256(path.read_bytes()).hexdigest()==sha,"Checksum mismatch "+name)
    files[name]=sha
print("Matched",len(files),"file hashes")
for name in files:
    if not name.endswith(".md"): continue
    p=root/name
    for ref in re.findall(r"\]\(([^)]*)\)",read(p)):
        if ref.startswith(("https://","#","mailto:")): continue
        dest=(p.parent/ref.split("#",1)[0]).resolve()
        check(root in dest.parents and dest.exists(),name+" broken link "+ref)
print("Internal document links resolved")
seen=set()
for folder,size in [(".",17),("theorem16",80),("lemma18",63)]:
    base=root/folder
    if folder!=".":
        print(run(base,"check_package.py").strip())
    l=base/"lean"
    log=read(l/"verification.txt")
    check("replaying Audit with --fresh" in log and log.strip().endswith("Kernel replay passed."),folder+" replay transcript")
    for f in l.glob("*.lean"):
        check(hashlib.sha256(f.read_bytes()).hexdigest()+" "+f.name in log.splitlines(),"Source mismatch "+str(f))
    audit=set(re.findall(r"#print axioms (Lacunary\.[\w.]+)",read(l/"Audit.lean")))
    ax=re.findall(r"'(Lacunary\.[\w.]+)' depends on axioms:\s*\[([^\]]*)\]",log)
    check(len(ax)==size and len(audit)==size and {n for n,_ in ax}==audit,folder+" public theorem list")
    for n,d in ax:
        check(set(t.strip() for t in d.split(","))<={"propext","Classical.choice","Quot.sound"},n)
    seen.update(audit)
check(len(seen)==141,"Unique theorem count")
print("Matched 141 distinct theorem names to archived Lean axiom reports")
direct = root / "lemma18-discrete"
print(run(direct, "check_package.py").strip())
local = {f.stem for f in (direct/"lean").glob("*.lean")}
log = read(direct/"lean"/"verification.txt")
check(set(re.findall(r"^replaying (\w+)$", log, re.M)) == local, "Discrete replay module list")
res=run(root,"audit_controls.py")
check(res.splitlines()==read(root/"checks.txt").splitlines(),"Control output changed")
print(res.strip())
print("Release checks passed. See README for fresh Lean replay instructions.")
