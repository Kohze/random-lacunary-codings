"""Check file and transcript consistency. No Lean execution or signature checking."""
from pathlib import Path
from hashlib import sha256
import re

root = Path(__file__).resolve().parent
def require(condition, message):
    if not condition:
        raise SystemExit(message)

def read(name):
    return (root/name).read_text(encoding="utf-8-sig")

manifest = {}
for line in read("SHA256SUMS").splitlines():
    digest, name = line.split("  ", 1)
    path = (root/name).resolve()
    require(root in path.parents and path.is_file() and name not in manifest, "Invalid entry " + name)
    require(sha256(path.read_bytes()).hexdigest() == digest, "Checksum mismatch in " + name)
    manifest[name] = digest

modules = {p.name for p in (root/"lean").glob("*.lean")}
transcript = read("lean/verification.txt")
checks = dict((name, digest) for digest,name in
              re.findall(r"^([0-9a-f]{64}) (\w+\.lean)$", transcript, re.M))
require(len(modules) == 36 and modules == checks.keys(), "Module mismatch")
for name in checks:
    require(manifest["lean/"+name] == checks[name], "Unverified source " + name)
require(transcript.rstrip().endswith("Kernel replay passed."), "Incomplete replay")
require("Axiom checks passed for 110 public theorems." in transcript, "Missing axiom audit")
names = set(re.findall(r"^#print axioms (\S+)$", read("lean/Audit.lean"), re.M))
require(len(names)==110, "Unexpected theorem count")
root_theorem = "Lacunary.lemma18_scales"
require("'"+root_theorem+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in transcript,
        "Unexpected dependency report")
reached = set()
for line in read("checks/trace.txt").splitlines():
    tag, theorem, target = line.split()
    require(tag=="EDGE" and theorem==root_theorem, "Malformed trace")
    reached.add(target)
for n in ("standardize_scales","lemma18","lemma18_direct","killed_walk_bounds",
          "WindowData.squeeze","StandardWalk.drift","walk_event_mass","schedule_bounds"):
    require("Lacunary."+n in reached, "Missing dependency " + n)
require(len(names & reached)==98, "Trace count mismatch")
print("Matched",len(manifest),"checksums, 36 Lean sources, 110 public declarations,",
      "and 98 public results in the local theorem trace.")
