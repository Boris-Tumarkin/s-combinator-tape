"""Verify the Lean package with the pinned Lean/Lake toolchain on PATH."""
from pathlib import Path
import os
import re
import subprocess
import sys

if hasattr(sys.stdout, 'reconfigure'):
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')

root = Path(__file__).resolve().parent
osrc = [root/"G3.lean", *sorted((root/"G3").glob("*.lean"))]
base = sorted((root/"STape").glob("*.lean"))
for path in osrc + base + [root/"Audit.lean",root/"RunLocks.lean"]:
    text = path.read_text(encoding="utf-8-sig")
    flags = re.findall(r"\b(?:sorry|admit|native_decide|axiom|unsafe)\b", text)
    if flags:
        raise RuntimeError(f"Review {path.name}: {flags}")
print(f"Source scan passed for {len(osrc)} G3 modules, {len(base)} STape modules and two checks.", flush=True)

def run(*cmd):
    print("> "+" ".join(cmd),flush=True)
    result = subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf8",errors="replace")
    print(result.stdout,flush=True,end="")
    result.check_returncode()
    return result.stdout

run("lake","env","lean","--version")
run("lake","build")
out = run("lake","env","lean","Audit.lean")
stored = (root/"audit.txt").read_text(encoding="utf-8-sig")
if out.splitlines()!=stored.splitlines():
    raise RuntimeError("The axiom output differs from the recorded run")
names = re.findall(r"^#print axioms (\S+)",(root/"Audit.lean").read_text(),re.M)
if len(names)!=len(out.splitlines()):
    raise RuntimeError("Axiom count mismatch")
for name,line in zip(names,out.splitlines()):
    if not line.startswith("'"+name+"' "):
        raise RuntimeError("Missing theorem "+name)
    if "does not depend on any axioms" not in line:
        deps = set(line.split("[")[1].split("]")[0].split(", "))
        if deps - {"propext","Quot.sound","Classical.choice"}:
            raise RuntimeError("Unexpected axioms for "+name)
print("Axiom checks passed:",len(names),flush=True)
run("lake","env","lean","RunLocks.lean")
if "--replay" in sys.argv:
    os.environ["LEAN_NUM_THREADS"]="1"
    run("lake","env","leanchecker","--fresh","-v","G3")
print("Checks finished.")
