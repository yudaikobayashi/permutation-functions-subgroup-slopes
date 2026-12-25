# Functions over a prime field whose slopes avoid a multiplicative subgroup, and planes of prime order with a large homology group

Notation: p is a prime, k divides p−1, C is the subgroup of index k in F_p^*, and f − c·id is the map x ↦ f(x) − cx.

**Theorem 1.** Let k ≥ 3 and p ≡ 1 (mod k), p > k^10. If f − c·id is a permutation of F_p for every c ∈ C ∪ {0}, then f is affine.

**Theorem 2.** For k = 4 the same holds for every prime p ≡ 1 (mod 4).

**Theorem 3.** Let Π be a projective plane of prime order p that is (P,ℓ)-transitive for a point P on a line ℓ, and let H be a group
of homologies with centre P and axis B (P ∉ B), k = (p−1)/|H|. If k ≤ 4, or p > k^10, then Π is Desarguesian.

For k = 2 and k = 3 the statement of Theorem 1 holds for all p (Propositions 27 and 28; known results, proved here again in a
few lines each). For k = 6 Theorem 1 fails for p = 13, 19, 31, 37 (explicit non-affine f). For k = 5 nothing is known for
61 ≤ p < 5^10.

Paper: [`paper/main.pdf`](paper/main.pdf) (21 pages). Lean 4 formalization of Theorem 1: [`lean/`](lean/) (see below).

> Most derivations and programs were made by AI (Claude, Anthropic) under the author's direction. Not peer reviewed.

## How the proof goes

1. The power sums Σ_x x^t f(x)^i vanish for all 0 ≤ t, i ≤ (p−1)/k (a square, not only the triangle t + i ≤ (p−1)/k + 1 that
   follows from the number of missing directions).
2. From this, more than half of the graph of f lies on a curve of bidegree (α, β) with α + β ≤ k (Proposition 17).
3. A line not containing the graph meets it in fewer than 2k²√p + 4k² points (Lemma 10); a hyperbola in fewer than (4k²+4k)√p
   points (Lemma 12); any other absolutely irreducible curve of small bidegree in about (k−1)²·2αβ·√p points (Lemma 13).
   These use Weil's bound, on the line (Lidl–Niederreiter Theorem 5.41) and on curves (Perel'muter 1969).
4. Steps 2 and 3 are incompatible for p > k^10.

Index 4 is done separately (Section 7): for p ≥ 17 the graph is reduced to "two lines" or "a line and a hyperbola", and both
are excluded by short algebraic arguments (Lemma 24: a curve of bidegree (α, β) that does not contain the graph misses at least
2e − α − β + 2 of its points, e = (p−1)/k; then Newton's identities and binomial coefficients mod p). p = 5 is two lines of
proof. p = 13 is a case distinction with 52 cases, printed in Appendix A.

## Status: what is proved by hand, what is computed, what is cited

- **Theorem 2 (k = 4, all p).** No computer for p ≠ 13. One cited result: Weil's bound for the quadratic character of a
  polynomial of degree ≤ 4 (Lemma 8, derived in the paper from Perel'muter 1969, which was read in the original); it is used once.
  For p = 13 the proof is the list of 52 cases in Appendix A. The list was found by a program (`code/p13_tree.py`), but every
  row can be checked by hand (13 points of a line against at most 12 chosen points). The exhaustive searches for p ≤ 41 and the
  Möbius-transformation searches of the earlier version are no longer part of the proof; they remain as independent confirmation.
- **k = 2 and k = 3 (Propositions 27, 28), all p.** By hand, self-contained. No dependence on Rédei–Megyesi, Gács 2003 or the
  earlier index-3 paper.
- **Theorem 3 (planes).** By hand from the above for k ≤ 4 (and from Theorem 1 for p > k^10). It no longer depends on any
  unread reference.
- **Theorem 1 (k ≥ 3, p > k^10).** By hand, using Perel'muter's theorem (read), the Hasse–Weil bound and Castelnuovo's
  inequality. The last two are cited from Stichtenoth's book, which was not consulted: the number of the Hasse–Weil bound
  (Theorem 5.2.3) was confirmed from the publisher's abstract of Chapter 5; the number and statement of Castelnuovo's inequality
  (Theorem 3.11.3) only from three papers quoting them. Both are standard.
- **Computed, not used in any proof:** the search results for k = 5, 6 (Section 10; the non-affine examples for k = 6 are
  verified directly), the floating-point thresholds of Remark 18, and the observation on q = 9, 25 in Section 11 (programs not
  included; marked as a report in the paper).
- **Literature.** Read in full: Ball–Gács (preprint of 10 Nov 2008; the journal data and the number of Theorem 2.4 were confirmed,
  the numbers of Conjecture 2.5 and Corollary 3.3 only in the preprint), Perel'muter 1969 (Russian original), Xiong–Yip
  (arXiv:2604.04126). Not read (records, abstracts or quotations only, and not used in proofs): Gács 2003, Lovász–Schrijver 1981,
  Rédei 1970, Carlitz 1960, McConnel 1963, Evans 1989, Ostrom 1957, Lidl–Niederreiter, Stichtenoth (see above).
- **Checking.** Not peer reviewed. The new arguments of this version (Lemma 24, Lemmas 25 and 26, Propositions 27 and 28) were
  proved again by separate AI runs that were given only the statements; the extension of Section 7 from p ≥ 53 to p ≥ 17 was
  checked step by step by another run; the finished text of the new parts was then read line by line by a further run, which
  found one gap in the proof of Lemma 25 (now repaired) and re-derived all 52 rows of Appendix A with its own program.
  Finally, two further runs were given only the statements (extracted by a separate run), proved all of them again before
  reading the printed proofs, and then compared line by line: one for the first version of the text, one for the new parts
  including all rows of Appendix A. They found no error.
- **Lean.** Theorem 1 is formalized in Lean 4 with Mathlib (`lean/`, about 6,750 lines, no `sorry`, standard axioms only)
  relative to two explicit hypotheses: `WeilPoly` (Lidl–Niederreiter Theorem 5.41 over F_p) and `CurveWeil` (character sums
  along an absolutely irreducible curve: Perel'muter's theorem with the Hasse–Weil bound, Castelnuovo's inequality and the
  facts on places used in the first part of the proof of Lemma 13). `CurveWeil` is larger than Theorem 9 of the paper, so
  that part of Lemma 13 is not machine-checked. Theorems 2 and 3 are not formalized. Details: [`lean/STATUS.md`](lean/STATUS.md);
  remarks on the paper made during the formalization: [`lean/FINDINGS.md`](lean/FINDINGS.md).
- We did not find Theorems 1 and 2 in the literature; the search did not include MathSciNet.

## Reproducing the computations

```
cd code
g++ -O2 -o dlx_search dlx_search.cpp
./dlx_search 41 4            # index 4, p = 41: TOTAL solutions=3 linear=3  (only affine)
./dlx_search 41 5            # index 5, p = 41
./dlx_search 31 6            # index 6, p = 31: 67 solutions, 5 affine
./dlx_search 37 6 -1 first   # stop at the first non-affine solution
python p13_tree.py           # Appendix A (k = 4, p = 13): builds the 52 cases and re-checks them; 'tex' prints the LaTeX
python verify_examples.py    # the non-affine examples for k = 6, p = 13, 19, 31, 37
python t2_moebius_check.py 13 113   # old Lemma 25 of the first version (not needed any more); count 0 for every p >= 17
python t1_moebius_check.py 13 113   # last step of the old proof of the two-lines lemma (not needed)
python thresholds.py         # Remark 18
python lemma_checks.py       # identity (2) of Lemma 10 and the formula of Lemma 16 on examples
```

- `dlx_search.cpp` (C++): all p-point sets containing (0,0) and (1,λ) that meet every line with slope in C ∪ {0, ∞} exactly once
  (exact cover, dancing links); λ runs over representatives of the k−1 cosets other than C. "Only affine" means
  `solutions = linear = k−1`. Each run above takes seconds. p = 61, k = 5 did not finish in 40 minutes.
- `recheck/`: programs of the fourth (re-verification) run, written without looking at the ones above.
  `g++ -O2 -o es exhaustive_search.cpp && ./es 13 6 sol_13_6.txt && ./es 19 6 sol_19_6.txt` (second exhaustive search; prints
  the number of solutions and of affine ones), then `python check_examples.py`; the other `check_*.py` run without arguments.
- Paper: `cd paper && pdflatex main.tex` twice.
- Lean: `cd lean && lake exe cache get && lake build` (Lean 4 v4.37.0-rc1, Mathlib of the same tag).

## License

Paper and text: CC BY 4.0 (`LICENSE`). Source code in `code/` and `lean/`: MIT (`code/LICENSE`).
