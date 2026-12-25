"""Index 4, p = 13: the search tree printed in Appendix A of the paper.

Gamma is a set of 13 points of F_13^2 meeting every line with slope in
{0, 1, 3, 9, infinity} exactly once, normalised to contain (0,0) and (1,lam),
lam in {2, 4}.  At each node we pick an uncovered line with slope in that set
and branch over the points of that line that are still allowed (a point is
allowed if its slope to every chosen point is outside the set).  The program
(1) builds a small tree, (2) prints it as LaTeX (argument "tex"), and
(3) re-checks every node of the tree from scratch with independent code
(function check).  Run:  python p13_tree.py        (summary + check)
                         python p13_tree.py tex    (LaTeX for the appendix)
"""
import sys
from functools import lru_cache
p = 13
DF = (0, 1, 3, 9)                       # finite slopes of the set D
LINES = [('v', x) for x in range(p)] + [(c, t) for c in DF for t in range(p)]

def on(l, P):
    x, y = P
    return x == l[1] if l[0] == 'v' else (y - l[0] * x) % p == l[1]

def lines_of(P):
    x, y = P
    return [('v', x)] + [(c, (y - c * x) % p) for c in DF]

def line_points(l):
    if l[0] == 'v':
        return [(l[1], y) for y in range(p)]
    return [(x, (l[0] * x + l[1]) % p) for x in range(p)]

def allowed(P, chosen):
    cov = set()
    for Q in chosen:
        cov.update(lines_of(Q))
    return not any(l in cov for l in lines_of(P))

def cands(l, chosen):
    return [P for P in line_points(l) if allowed(P, chosen)]

@lru_cache(maxsize=None)
def best(chosen):
    """smallest tree below the node 'chosen' (a sorted tuple): (size, line, children)"""
    if len(chosen) == p:
        return (1, None, ())
    cov = set()
    for Q in chosen:
        cov.update(lines_of(Q))
    opts = []
    for l in LINES:
        if l in cov:
            continue
        opts.append((len(cands(l, chosen)), l))
    m = min(o[0] for o in opts)
    if m == 0:
        l = [o[1] for o in opts if o[0] == 0][0]
        return (1, l, ())
    res = None
    for n, l in opts:
        if n != m:
            continue
        ch = cands(l, chosen)
        size = 1 + sum(best(tuple(sorted(chosen + (P,))))[0] for P in ch)
        if res is None or size < res[0]:
            res = (size, l, tuple(ch))
    return res

def lname(l):
    if l[0] == 'v':
        return 'x=%d' % l[1]
    if l[0] == 0:
        return 'y=%d' % l[1]
    if l[0] == 1:
        return 'y-x=%d' % l[1]
    return 'y-%dx=%d' % l

def walk(chosen, new, depth, out, stats):
    size, l, ch = best(tuple(sorted(chosen)))
    stats['nodes'] += 1
    if len(chosen) == p:
        f = [None] * p
        for x, y in chosen:
            f[x] = y
        out.append((depth, new, 'SOL', f))
        stats['sols'].append(f)
        return
    if not ch:
        stats['dead'] += 1
    out.append((depth, new, l, ch))
    for P in ch:
        walk(chosen + [P], P, depth + 1, out, stats)

def check(out, lam):
    """independent re-check of the printed tree: replay it with a stack"""
    stack = []
    base = [(0, 0), (1, lam)]
    sols = []
    for depth, new, l, ch in out:
        stack = stack[:max(depth - 1, 0)]
        if new is not None:
            stack.append(new)
        assert len(stack) == depth
        chosen = base + stack
        # chosen points are pairwise compatible
        for i in range(len(chosen)):
            for j in range(i):
                (x1, y1), (x2, y2) = chosen[i], chosen[j]
                assert x1 != x2 and y1 != y2
                s = (y1 - y2) * pow(x1 - x2, p - 2, p) % p
                assert s not in DF
        if l == 'SOL':
            assert len(chosen) == p
            sols.append(sorted(chosen))
            continue
        # the line is not covered and its allowed points are exactly ch
        assert not any(on(l, Q) for Q in chosen)
        real = []
        for P in line_points(l):
            ok = True
            for Q in chosen:
                if P[0] == Q[0] or P[1] == Q[1]:
                    ok = False
                    break
                s = (P[1] - Q[1]) * pow(P[0] - Q[0], p - 2, p) % p
                if s in DF:
                    ok = False
                    break
            if ok:
                real.append(P)
        assert sorted(real) == sorted(ch), (chosen, l, real, ch)
    return sols

def main():
    tex = len(sys.argv) > 1 and sys.argv[1] == 'tex'
    for lam in (2, 4):
        out, stats = [], {'nodes': 0, 'dead': 0, 'sols': []}
        walk([(0, 0), (1, lam)], None, 0, out, stats)
        sols = check(out, lam)
        assert len(sols) == 1 and all(y == lam * x % p for x, y in sols[0])
        if not tex:
            print('lam=%d: %d nodes, %d dead ends, %d solution(s): %s; tree re-checked'
                  % (lam, stats['nodes'], stats['dead'], len(sols), stats['sols']))
            continue
        print('%% lam = %d: %d nodes' % (lam, stats['nodes']))
        print('\\noindent\\emph{The case $\\lambda=%d$.}\\par' % lam)
        print('{\\footnotesize\\begin{flushleft}')
        for depth, new, l, ch in out:
            ind = '\\hspace*{%.1fem}' % (1.2 * depth)
            head = '' if new is None else '$+(%d,%d)$: ' % new
            if l == 'SOL':
                print(ind + head + 'all 13 points chosen; $\\G=\\{y=%dx\\}$.\\\\' % lam)
            elif not ch:
                print(ind + head + '$%s$: none.\\\\' % lname(l))
            else:
                print(ind + head + '$%s$: %s.\\\\' % (lname(l), ', '.join('$(%d,%d)$' % P for P in ch)))
        print('\\end{flushleft}}')

main()
