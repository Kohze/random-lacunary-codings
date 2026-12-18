"""Verify compatibility of the two project snapshots without sharing build directories."""
from pathlib import Path
import hashlib
import re
import sys

here = Path(__file__).resolve().parent
other = Path(sys.argv[1]).resolve()
target = Path(sys.argv[2]).resolve()

def inspect(d):
    for line in (d/"SHA256SUMS").read_text(encoding="utf8").splitlines():
        checksum, name = line.split("  ", 1)
        file = (d/name).resolve()
        if d not in file.parents or hashlib.sha256(file.read_bytes()).hexdigest() != checksum:
            raise ValueError("File check failed in "+str(d))
    ns = set(re.findall(r"^#print axioms (\S+)",(d/"Audit.lean").read_text(),re.M))
    return {p.name: p.read_bytes() for p in d.glob("*.lean") if p.name != "Audit.lean"}, ns

a, na = inspect(here)
b, nb = inspect(other)
if set(a)&set(b) != {"ConditionalOutcome.lean","FilterLimit.lean","InnovationTail.lean","JointCylinder.lean","JointFilter.lean","JointSaturation.lean","MaskedAC.lean","ProductLikelihood.lean","TailLaw.lean"} or any(a[k] != b[k] for k in set(a)&set(b)):
    raise ValueError("Incompatible source versions")
if len(na|nb) != 884 or len(a|b) != 316:
    raise ValueError("Unexpected project inventory")
target.mkdir()
for name, data in (a|b).items():
    (target/name).write_bytes(data)
for file in ["lean-toolchain"]:
    (target/file).write_bytes((here/file).read_bytes())
audit = "".join("import "+Path(name).stem+"\n" for name in sorted(a|b)) + "\n"
audit += "".join("#print axioms "+n+"\n" for n in sorted(na|nb))
(target/"Audit.lean").write_text(audit,encoding="utf8",newline="\n")
lake = (here/"lakefile.toml").read_text().split("[[lean_lib]]")[0]
for name in sorted((a|b).keys()|{"Audit.lean"}):
    lake += '[[lean_lib]]\nname = "'+Path(name).stem+'"\n\n'
(target/"lakefile.toml").write_text(lake,encoding="utf8")
script = (here/"replay.py").read_text(encoding="utf8")
script = script[:script.index("if names != set(")]+"if names != set("+repr(sorted(na|nb))+"):\n"+script[script.index('    raise SystemExit("Incorrect set'):]
(target/"replay.py").write_text(script,encoding="utf8")
print("Combined sources for",len(na|nb),"named declarations are in",target)
