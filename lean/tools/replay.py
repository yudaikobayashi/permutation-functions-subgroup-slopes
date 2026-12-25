"""Replay the declarations of the listed modules in the Lean kernel with `leanchecker`.
usage: python tools/replay.py <modules.txt> <out.log> [jobs]
Needs LEAN_PATH (take it from `lake env printenv LEAN_PATH`).  Resumable: modules already
recorded as OK in <out.log> are skipped."""
import subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
mods = [l.strip() for l in open(sys.argv[1]) if l.strip()]
out = sys.argv[2]
jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 6
done = set()
if os.path.exists(out):
    for l in open(out, encoding="utf-8"):
        p = l.split()
        if len(p) >= 2 and p[0] == "OK": done.add(p[1])
todo = [m for m in mods if m not in done]
print(len(mods), "modules,", len(todo), "to do", flush=True)
f = open(out, "a", encoding="utf-8")
def run(m):
    t = time.time()
    r = subprocess.run(["leanchecker", m], capture_output=True, text=True, encoding="utf-8", errors="replace",
                       creationflags=getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0))
    msg = (r.stdout + r.stderr).strip().replace("\n", " | ")[:500]
    f.write(("OK " if r.returncode == 0 else "FAIL ") + m + " %ds %s\n" % (time.time() - t, msg)); f.flush()
with ThreadPoolExecutor(jobs) as ex: list(ex.map(run, todo))
print("finished", flush=True)
