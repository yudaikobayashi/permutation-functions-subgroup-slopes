"""Word-boundary search for dangerous constructs in the external source files of the import
closure.   usage: python tools/closure.py . | python tools/srcscan.py . [-v]
Prints, for each pattern, the number of matching lines; with -v also the lines."""
import re, sys
sys.stdout.reconfigure(encoding="utf-8")
root = sys.argv[1]; verbose = "-v" in sys.argv
pk = {"PaperLib": root + "/.lake/packages/PaperLib", "TauCeti": root + "/.lake/packages/TauCeti"}
pats = ["sorry", "native_decide", r"decide\s*\+native", "implemented_by", "unsafe", "ofReduceBool", "reduceBool",
        "trustCompiler", "skipKernelTC", r"set_option\s+debug\.", r"set_option\s+bootstrap\.", "addDecl",
        "modifyEnv", "setEnv", "run_cmd", "run_meta", "run_elab", "initialize", "csimp", "elab", "elab_rules",
        "macro", "macro_rules", "syntax", "megatheorem", "axiom", "extern", "opaque", "partial", "notation",
        "admit", "sorryAx", "stop", "declare_syntax_cat", "attribute"]
files = []; lines = 0
hits = {p: [] for p in pats}
for m in sys.stdin:
    m = m.strip(); top = m.split(".")[0]
    if top not in pk: continue
    f = pk[top] + "/" + m.replace(".", "/") + ".lean"
    files.append(f)
    for i, l in enumerate(open(f, encoding="utf-8"), 1):
        lines += 1
        for p in pats:
            if re.search(r"(?<![\w.])" + p + r"(?![\w])", l): hits[p].append("%s:%d: %s" % (m, i, l.rstrip()))
print(len(files), "external files,", lines, "lines")
for p in pats:
    print("%-28s %d" % (p, len(hits[p])))
    if verbose:
        for h in hits[p]: print("    " + h)
