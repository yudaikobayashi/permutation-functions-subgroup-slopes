import re, sys, os
root = sys.argv[1]
pk = {"PaperLib": root + "/.lake/packages/PaperLib", "TauCeti": root + "/.lake/packages/TauCeti", "IndexK": root, "scripts": root + "/.lake/packages/TauCeti"}
todo = sys.argv[2:] or ["IndexK"]   # roots; default: the whole project
seen = set(); ext = set()
imp = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
while todo:
    m = todo.pop()
    if m in seen: continue
    top = m.split(".")[0]
    if top not in pk: ext.add(top); continue
    seen.add(m)
    p = pk[top] + "/" + m.replace(".", "/") + ".lean"
    if not os.path.exists(p): print("MISSING", m, file=sys.stderr); continue
    src = open(p, encoding="utf-8").read()
    # imports only in header: strip block comments first
    todo += imp.findall(src)
for m in sorted(seen): print(m)
print("EXT", sorted(ext), file=sys.stderr)
