# Functions over a prime field whose slopes avoid a multiplicative subgroup, and planes of prime order with a large homology group

Notation: p is a prime, k divides p−1, C is the subgroup of index k in F_p^*, and f − c·id is the map x ↦ f(x) − cx.

**Theorem 1.** Let k ≥ 3 and p ≡ 1 (mod k), p > k^10. If f − c·id is a permutation of F_p for every c ∈ C ∪ {0}, then f is affine.

**Theorem 2.** For k = 4 the same holds for every prime p ≡ 1 (mod 4).

**Theorem 3.** Let Π be a projective plane of prime order p that is (P,ℓ)-transitive for a point P on a line ℓ, and let H be a group
of homologies with centre P and axis B (P ∉ B), k = (p−1)/|H|. If k ≤ 4, or p > k^10, then Π is Desarguesian.

For k = 2 and k = 3 the statement of Theorem 1 holds for all p (Propositions 28 and 29; proved here again in a
few lines each). Both are known: k = 2 follows from the Rédei–Megyesi theorem (in terms of functions: Stothers 1990, Theorem 2; R. J. Evans, Greene and
Niederreiter 1992, Theorem 1 with q = p), and k = 3 from Gács 2003 or Ball–Gács 2009. For k = 6 Theorem 1 fails for p = 13, 19, 31, 37 (explicit non-affine f). For k = 5 nothing is known for
61 ≤ p < 5^10.

**Proposition 31 (no Weil bound).** Let k ≥ 3 and (p−1)/k ≥ 5k² + 4k + 1. Then the whole graph of f lies on a curve Φ = 0 with
deg_x Φ + deg_y Φ ≤ k, and on the union of at most k/2 absolutely irreducible curves of this kind. (This is the conclusion of a
conjecture of Ball and Gács for these f.)

Paper: [`paper/main.pdf`](paper/main.pdf) (28 pages). Lean 4 formalization: [`lean/`](lean/) (Theorems 1, 2 and 3 are
machine-checked without hypotheses; the proof of Theorem 1 uses two external libraries; see below).

> Most derivations and programs were made by AI (Claude, Anthropic) under the author's direction. Not peer reviewed.

## How the proof goes

1. The power sums Σ_x x^t f(x)^i vanish for all 0 ≤ t, i ≤ (p−1)/k (a square, not only the triangle t + i ≤ (p−1)/k + 1 that
   follows from the number of missing directions).
2. From this, more than half of the graph of f lies on a curve of bidegree (α, β) with α + β ≤ k (Proposition 17).
3. A line not containing the graph meets it in fewer than 2k²√p + 4k² points (Lemma 10); a hyperbola in fewer than (4k²+4k)√p
   points (Lemma 12); any other absolutely irreducible curve of bidegree (α, β), α + β ≤ k, in at most (k⁴−1)√p points (Lemma 13).
   Lemmas 10 and 12 use Weil's bound for character sums on the line (Lidl–Niederreiter Theorem 5.41); Lemma 13 uses the
   Hasse–Weil bound for the function field of the curve and of two Kummer extensions of it.
4. Steps 2 and 3 are incompatible for p > k^10.

Only step 3 uses these bounds, and only Theorem 1 depends on them. Section 9 (Lemma 30, Proposition 31) repeats step 2 on the
points left over, with weights, and puts the whole graph on a curve of degree ≤ k without character sums; what then remains for
Theorem 1 is to exclude low-degree curves other than lines (Remark 32), and for that we only have step 3.

Index 4 is done separately (Section 7): for p ≥ 17 the graph is reduced to "two lines" or "a line and a hyperbola", and both
are excluded by short algebraic arguments (Lemma 25: a curve of bidegree (α, β) that does not contain the graph misses at least
2e − α − β + 2 of its points, e = (p−1)/k; then Newton's identities and binomial coefficients mod p). The one place where an earlier version used Weil's bound (a curve
of bidegree (2,2)) is now Lemma 23: for p ≥ 17, a polynomial of degree ≤ 4 whose values on F_p are all squares is a constant times
a square; the proof is ten lines of polynomial algebra (compare Δ^((p+1)/2) with Δ + (x^p − x)Δ'/2 modulo (x^p − x)²). p = 5 is two lines of
proof. p = 13 is a case distinction with 52 cases, printed in Appendix A.

## Status: what is proved by hand, what is computed, what is cited

- **Theorem 2 (k = 4, all p).** No computer for p ≠ 13, and **no cited result**: the proof is elementary and self-contained
  (Weil's bound is no longer used; Lemma 23 replaces it).
  For p = 13 the proof is the list of 52 cases in Appendix A. The list was found by a program (`code/p13_tree.py`), but every
  row can be checked by hand (13 points of a line against at most 12 chosen points). The exhaustive searches for p ≤ 41 and the
  Möbius-transformation searches of the earlier version are no longer part of the proof; they remain as independent confirmation.
- **k = 2 and k = 3 (Propositions 28, 29), all p.** By hand, self-contained. No dependence on Rédei–Megyesi, Gács 2003 or the
  earlier index-3 paper ([prime-order-planes-homology-index-3](https://github.com/yudaikobayashi/prime-order-planes-homology-index-3)).
- **Theorem 3 (planes).** By hand from the above; for k ≤ 4 it uses no cited result at all, for k ≥ 5 it depends on the cited
  theorems through Theorem 1.
- **Proposition 31 (whole graph on a curve of degree ≤ k).** By hand, self-contained.
- **Theorem 1 (k ≥ 3, p > k^10).** The only result that depends on cited theorems: Weil's bound on the line (Lemmas 10, 12),
  and for Lemma 13 the Hasse–Weil bound, the genus formula for Kummer extensions and Riemann's inequality
  g ≤ (α−1)(β−1). Proved by hand and formalized in Lean 4 without hypothesis (`lean/STATUS.md`); in Lean the cited theorems
  are not assumed but taken from libraries, see below. The three results on function fields are cited from Stichtenoth's book,
  which was not consulted: the numbers were taken from papers quoting them and from the publisher's abstract, and the
  statements agree with those of the Lean libraries. An earlier version proved Lemma 13 from Perel'muter's theorem, with a
  better constant; that bound is now Remark 14(b) and is not used.
- **Computed, not used in any proof:** the search results for k = 5, 6 (Section 11; the non-affine examples for k = 6 are
  verified directly), the floating-point thresholds of Remark 18, and the observation on q = 9, 25 in Section 12 (programs not
  included; marked as a report in the paper).
- **Literature.** Read in full: Ball–Gács (preprint of 10 Nov 2008; the journal data and the number of Theorem 2.4 were confirmed,
  the numbers of Conjecture 2.5 and Corollary 3.3 only in the preprint), Perel'muter 1969 (Russian original), Xiong–Yip
  (arXiv:2604.04126). Also read: Wan–Mullen–Shiue, Proc. Edinburgh Math. Soc. 38 (1995) 133–149 (bounds, in terms of the degree
  of f, for the number of c such that f(x) + cx is a permutation). Also read in full: Stothers, Glasgow Math. J. 32 (1990) 165–171, and
  R. J. Evans–Greene–Niederreiter, Michigan Math. J. 39 (1992) 405–413 (both contain the case k = 2: Stothers, Theorem 2;
  Evans–Greene–Niederreiter, Theorem 1 with q = p), and Lovász–Schrijver 1981; none of the three treats k ≥ 3.
  Read in part: McConnel 1963 (pp. 127–129, statement of Theorem 1), Ostrom 1957 (Theorem 9).
  Not read (records, abstracts or quotations only, and not used in proofs): Gács 2003, Rédei 1970, Carlitz 1960, Evans 1989,
  Lidl–Niederreiter, Stichtenoth (see above).
- **Checking.** Not peer reviewed. The new arguments of this version (Lemma 25, Lemmas 26 and 27, Propositions 28 and 29) were
  proved again by separate AI runs that were given only the statements; the extension of Section 7 from p ≥ 53 to p ≥ 17 was
  checked step by step by another run; the finished text of the new parts was then read line by line by a further run, which
  found one gap in the proof of Lemma 26 (now repaired) and re-derived all 52 rows of Appendix A with its own program.
  The statements added last (Lemma 23, Lemma 25(3), Lemma 30, Proposition 31) were each proved again by a separate run given
  only the statement, with numerical tests (all polynomials of degree ≤ 4 for p = 17, 19, 23; Lemma 25 on the non-affine
  examples with k = 6); the printed proofs of these four were then read line by line by a further run, which found no error.
  Finally, two further runs were given only the statements (extracted by a separate run), proved all of them again before
  reading the printed proofs, and then compared line by line: one for the first version of the text, one for the parts added
  later including all rows of Appendix A. They found no error.
- **Lean 4, no `sorry`, standard axioms only** (`lean/`, about 19,000 lines; details in [`lean/STATUS.md`](lean/STATUS.md)):
  - **Theorem 2, Propositions 28 and 29, and Theorem 3 for k ≤ 4 are machine-checked without any hypothesis**
    (`IndexK.theorem2`, `propK2`, `propK3`, `theorem3_small`). Theorem 3 is stated with Mathlib's
    `Configuration.ProjectivePlane` and concludes with an incidence-preserving bijection onto PG(2,p). The case p = 13 is the
    table of Appendix A, checked by kernel evaluation.
  - **Theorem 1 and Theorem 3 in all cases are machine-checked without any hypothesis** (`IndexK.theorem1_unconditional`,
    `theorem3_unconditional`). The proofs of Lemmas 8, 10, 12 (Weil's bound on the line, proved in Lean as
    `IndexK.Weil.weilPoly`) and of Lemma 13 use two external libraries besides Mathlib:
    [formal-papers](https://github.com/google-deepmind/formal-papers) (PaperLib) and
    [TauCeti](https://github.com/TauCetiProject/TauCeti), both Apache-2.0 and both written by AI, pinned by commit hash in
    `lean/lakefile.toml`. Taken from them: places of function fields, the Hasse–Weil bound, the genus formula for Kummer
    extensions, Riemann's inequality, Kummer's theorem on places, and the number of points of an absolutely irreducible
    plane curve. The statements of Theorems 1–3 are written with Mathlib's definitions only, so the libraries enter only
    through kernel-checked proofs; the modules used contain no axiom (PaperLib as a whole does contain axioms, in modules
    not imported here). What was checked about them is recorded in `lean/STATUS.md`, with the lists in `lean/audit/`.
    A build from an empty folder through GitHub alone was not run.
  - The Lean proof of Lemma 13 follows the printed one, with the same constants. The sharper bound of Remark 14(b) is
    formalized only relative to a hypothesis (`CurveWeil`), and is not used.
  - Not formalized: Lemma 25(3), Lemma 30, Proposition 31 (Section 9).
  - Remarks on the paper made during the formalization (steps left implicit, hypotheses not needed): [`lean/FINDINGS.md`](lean/FINDINGS.md).
- We did not find Theorems 1 and 2 in the literature we searched; the search did not include MathSciNet. They are different from the
  Carlitz–McConnel theorem: that theorem assumes that all slopes lie in one proper subgroup; here the slopes only avoid 0 and a
  subgroup, and may fill the other k − 1 cosets.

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
- Lean: `cd lean && lake exe cache get && lake build` (Lean 4 v4.37.0, Mathlib of the same tag). Lake also downloads the two
  external libraries (several GB) and compiles about 1,100 modules of TauCeti (about an hour).

## License

Paper and text: CC BY 4.0 (`LICENSE`). Source code in `code/` and `lean/`: MIT (`code/LICENSE`), except that `lean/IndexK/Curve/Model/Fiber.lean` and
`lean/IndexK/Curve/Kummer/Basic.lean` contain proofs adapted from formal-papers and TauCeti (Apache-2.0, see the file headers).
