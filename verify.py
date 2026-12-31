"""Recompile every module with a clean, separate output directory and audit dependencies."""
from pathlib import Path
import subprocess as sp
import tempfile, os, re, json, hashlib, sys

base = Path(__file__).resolve().parent
os.chdir(base)
def check(ok, reason):
    if not ok:
        raise SystemExit(reason)

def output(*cmd, env=None):
    return sp.check_output(cmd, text=True, env=env).strip()

version = output("lean","--version")
check("version 4.34.1," in version,version)
print(version)
manifest = json.loads(Path("lake-manifest.json").read_text())
packages = Path(".lake/packages").resolve()
for p in manifest["packages"]:
    rev = output("git", "-C", str(packages / p["name"]), "rev-parse", "HEAD")
    check(rev == p["rev"], "Wrong revision for " + p["name"])
    print(p["name"],rev)
modules = ["Core15","Local15","Counting","Incidence","Main15","Witness","Order15"]
names = ["Tournament.impossible15","Tournament.upper_bound","Tournament.contains_iff",
         "force_family","force_fifteen","all_large","historical_disproof",
         "log_formula_false","Witness.tight","exact_fifteen","strict_at_fifteen"]
names = ["Order15."+n for n in names]
check(Path("Audit.lean").read_text()=="import Order15\n"+"".join("#print axioms "+n+"\n" for n in names),
      "Audit target mismatch")
check({p.stem for p in base.glob("*.lean")} == set(modules+["Audit"]),"Unexpected Lean files")
with tempfile.TemporaryDirectory() as folder:
    # No compiled file from the project's .lake/build is on this search path.
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([folder]+[str(packages/p["name"]/".lake/build/lib/lean")
                                                   for p in manifest["packages"]])
    for module in modules:
        src = Path(module+".lean")
        check(not re.search(r"\b(axiom|sorry|admit|native_decide|unsafe|implemented_by|opaque|extern)\b",src.read_text()),
              "Check unexpected dependency in "+src.name)
        sp.run(["lean","-DwarningAsError=true","-o",str(Path(folder)/(module+".olean")),str(src)],
               check=True,env=env)
        print(src.name,hashlib.sha256(src.read_bytes()).hexdigest())
    audit = output("lean","-DwarningAsError=true","Audit.lean",env=env)
    seen = []
    for line in audit.splitlines():
        m = re.fullmatch(r"'(.+?)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        check(m and set((m[2] or "").split(", ")) <= {"","propext","Classical.choice","Quot.sound"},line)
        seen.append(m[1])
        print(line)
    check(seen==names,"Missing audit result")
print("PASS",len(names),"audited results")
print(output(sys.executable,"independent.py"))
