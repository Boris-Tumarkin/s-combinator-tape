"""Run all six finite checks from a clean extraction using Python 3.10+."""
import subprocess
import sys
from pathlib import Path

root=Path(__file__).resolve().parents[1]
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
for name in ("crossing/locks.py", "arithmetic/rails.py",
             "paired/supply.py", "paired/double.py", "crossing/signs.py",
             "crossing/events.py"):
    print("=== "+name,flush=True)
    file=root/name
    subprocess.run([sys.executable,"-B",file.name],cwd=file.parent,check=True)
print("All six programs completed.")
