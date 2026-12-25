# Lean formalization — status

Last update: 2026-12-25. Lean 4 v4.37.0, Mathlib v4.37.0, plus two external libraries (below).

## Result

All in one Lake project, `lake build` of the default target `IndexK`; every `#print axioms` gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`, `native_decide`, added axiom,
`implemented_by` or `extern` in `IndexK/`.

| paper | Lean theorem (file) | hypotheses | uses the external libraries |
|---|---|---|---|
| **Theorem 1** (k ≥ 3, p > k^10) | `IndexK.theorem1_unconditional (p k) : Theorem1 p k` (`Curve/Theorems.lean`) | none | yes |
| **Theorem 2** (index 4, all p) | `IndexK.theorem2 (p) : IndexStmt p 4` (`Index4/Main.lean`) | none | no |
| Propositions 28, 29 (index 2, 3) | `IndexK.propK2`, `IndexK.propK3` | none | no |
| **Theorem 3**, k ≤ 4 | `IndexK.theorem3_small` (`Index4/Main.lean`) | none | no |
| **Theorem 3**, all cases (k ≤ 4 or p > k^10) | `IndexK.theorem3_unconditional` (`Curve/Theorems.lean`); on functions: `theorem3Fun_unconditional` | none | yes (for k ≥ 5) |
| Weil's bound, polynomial argument (Lidl–Niederreiter 5.41, prime field) | `IndexK.Weil.weilPoly (p) : WeilPoly p` (`Weil/Plane.lean`) | none | yes |
| Lemma 13 in the form used in §6 (curves of bidegree ≠ (1,1)) | `IndexK.curveBoundX (p k) : CurveBoundX p k` (`Curve/Main.lean`), from `IndexK.curveCount (p k) : CurveCount p k` (`Curve/Count.lean`) | none | yes |

So two levels, and nothing of the paper's Theorems 1–3 rests on a hypothesis:

1. **No hypothesis, Mathlib only**: Theorem 2, Propositions 28 and 29, Theorem 3 for k ≤ 4, and
   every lemma of the tables below except those listed in 2.
2. **No hypothesis, but the proof uses the external libraries**: `weilPoly`, hence Lemma 8
   (`LW.lemmaW p (Weil.weilPoly p)`), Lemmas 10 and 12; `curveCount`, `curveBoundX`; Theorem 1;
   Theorem 3 for k ≥ 5.

The statements `Theorem1 p k`, `IndexStmt p k`, `Theorem3Fun p k` and the statement of Theorem 3
are written with Mathlib's definitions only (`Defs.lean`, `Index4/Defs.lean`, `Weil/Defs.lean`).

### The earlier conditional theorems (kept)

`theorem1 (W : WeilPoly p) (CW : CurveWeil p)`, `theorem3 (W) (CW)` (`Main.lean`,
`Index4/Main.lean`) and `theorem1' (CW : CurveWeil p)`, `theorem3'`, `theorem3Fun'`
(`Theorems.lean`) are kept unchanged. They follow the proof of Lemma 13 in an earlier version of the paper
(`lemmaX : LemmaX p k e`, from `CurveWeil p`). The hypothesis `CurveWeil p` (`IndexK/Defs.lean`;
Perel'muter's bound for a character sum along a curve, Theorem 9 of the paper, in the form
needed) is **not proved** in Lean; it is no longer used by Theorems 1 and 3.

## Lemma 13 in Lean

The paper proves Lemma 13 from **numbers of points only** (Steps 1–4 of its proof), and the Lean
proof follows the same steps with the same constants. An earlier version of the paper used
Theorem 9 (Perel'muter 1969: a bound for a multiplicative character sum along a curve), which
gives a better constant (now Remark 14(b)); Lean has no such theorem available, it would need
the L-function of a character of a function field of positive genus.

* For an absolutely irreducible Ψ of bidegree (α,β), α ≥ 2, let K be the function field of Ψ = 0,
  𝒬 the rational places of K without pole of x, y, and a_P = (y - y_P)/(x - x_P). For Q ∈ 𝒬 let
  c_Q = number of good points P of Γ on the curve with a_P(Q) ∈ C. Property (P) gives c_Q = 0
  for the n places over these good points.
* Σ_Q c_Q = Σ_P n₁(P) and Σ_Q c_Q² = Σ_{P,P'} n₂(P,P'), where k·n₁(P) and k²·n₂(P,P') are, up to
  the places over zeros and poles, the numbers of rational places of the Kummer covers
  K₁ = K(z), z^k = a_P, and K₂ = K₁(w), w^k = a_{P'}.
* The Hasse–Weil bound `|N₁ - (q+1)| ≤ 2g√q` for the function fields K, K₁, K₂, the genus formula
  for Kummer extensions and Riemann's inequality g(K) ≤ (α-1)(β-1) give
  `|k n₁ - (p+1)| ≤ errOne`, `|k² n₂ - (p+1)| ≤ errTwo`, with
  errOne = (2kαβ - 2(α+β) + 2)√p + 2k(α+β),
  errTwo = (2k²αβ + (2k²-4k)(α+β) + 2)√p + 3k²(α+β).
  This is the statement `CurveCount p k` (`Curve/Defs.lean`, Mathlib notions only).
* n·n² ≤ Σ_Q (k c_Q - n)² then gives n² ≤ 2k(p+1+E₁) + n(E₂ + 2E₁ + E₀), E₀ = 2(α-1)(β-1)√p,
  hence |Γ ∩ Z(Ψ)| ≤ E₂ + 2E₁ + E₀ + √(2k(p+1+E₁)) + 2αβ (`LXC.main_core2`).

Comparison with the earlier proof:

| | earlier proof (Remark 14(b)) | paper (Lemma 13) and Lean (`Curve/`) |
|---|---|---|
| tool | Theorem 9 (Perel'muter) and Hasse–Weil, Castelnuovo | Hasse–Weil for K, K₁, K₂; Kummer genus formula; Riemann's inequality; Kummer's theorem on places; fundamental inequality |
| coefficient of √p in the bound | 2αβ(k-1)² | 2αβ(k+1)² + (2k²-4k-6)(α+β) + 8 (each of the curves is bounded separately) |
| what §6 uses | (k⁴/2 + 2k)√p + k³ | \|Γ ∩ Z(Θ)\| ≤ (k⁴-1)√p for α+β ≤ k, (α,β) ≠ (1,1) (`CurveBoundX p k`) |
| threshold | p > k^10 | p > k^10, kept for every k ≥ 3 |

The threshold survives because 2αβ(k+1)² + (2k²-4k-6)(α+β) + 8 + k + 2 ≤ k⁴ for α+β ≤ k
(`LXC.shape_bound`): k = 3 only (2,1), 77 ≤ 81; k = 4 worst case (2,2), 254 ≤ 256; k ≥ 5 with
αβ ≤ k²/4. The sharper constant (k-1)² is not proved in Lean. Lean
has no theorem of the exact form of Lemma 13; its bound is the intermediate result
`LXC.main_core2`, and the form used in §6 is `CurveBoundX`.

`Curve/Theorems.lean` contains `Fin.curve_bound'` and `Fin.theorem1_of_lemmas'`: copies of
`Fin.curve_bound` (`Final/Part2.lean`) and `Fin.theorem1_of_lemmas` (`Final.lean`) in which the
hypothesis `hX : LemmaX p k e` is replaced by `hXb : CurveBoundX p k` and the last case of
`curve_bound` by `exact hXb …`. Nothing else differs; the other lemmas (Proposition 17, Lemmas
10, 12, the factorization of §6) are the same Lean theorems as before.

## External dependencies and how they are pinned

`lakefile.toml` requires three packages by git URL and **full commit hash**; `lake-manifest.json`
records the same hashes (and those of Mathlib's own dependencies).

| package | repository | commit | tag | license |
|---|---|---|---|---|
| mathlib | github.com/leanprover-community/mathlib4 | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | v4.37.0 | Apache-2.0 |
| TauCeti | github.com/TauCetiProject/TauCeti | `8da081f38942c3b2b4930ac863f772106d6ef9d8` (2026-12-16) | v4.37.0 | Apache-2.0 |
| PaperLib | github.com/google-deepmind/formal-papers | `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7` (2026-12-24, branch main, 37 commits after its tag v4.37.0) | — | Apache-2.0 |

Method chosen: **`require` with pinned commits.** Reason: the upstream `lakefile.toml` of
formal-papers (package name `PaperLib`) can be required as it is — it requires Mathlib `v4.37.0`
and TauCeti `v4.37.0`, the same commits as above, and Lake builds only the imported modules
(13 of PaperLib, 1,129 of TauCeti; list: `audit/external_modules.txt`, made by
`tools/closure.py`). With the upstream lakefile the 13 PaperLib modules compile under its own
options, including `warningAsError = true`. Adding `Curve/` did not enlarge the PaperLib part
(the same 13 modules; `FunctionFieldWeil` was already imported by `PlaneCurveBound`); it added
27 TauCeti modules.

Licenses were read in the checked-out files: `.lake/packages/PaperLib/LICENSE` and
`.lake/packages/TauCeti/LICENSE` are the Apache License 2.0 text (202 and 201 lines, appendix
unfilled); the source files carry "Copyright (c) 2026 The PaperLib contributors" / "The Tau Ceti
contributors … Released under Apache 2.0 license". The libraries themselves are not redistributed
here, with one exception to know: two proofs in `Curve/` are **adapted copies of private lemmas**
of the libraries, with the source named in the file header —
`Curve/Model/Fiber.lean` (first half from PaperLib's private `card_fiber_eq_at_good_point`,
counting step after TauCeti's private `exists_injective_restrict_eq_of_prod_eq`) and
`Curve/Kummer/Basic.lean` (`card_rational_fibre_le`, from PaperLib's private
`card_places_over_le_finrank`). Both libraries are Apache-2.0; a public repository carrying these
files should keep those headers.

Cost for someone who builds from the lakefile alone: Lake clones both repositories in full
(GitHub reports about 1.5 GB and 1.7 GB; the formal-papers working tree is 3.2 GB) and compiles
the 1,129 TauCeti modules (about 1 h on 16 threads), unless TauCeti's own cache service is used.

## The external theorems

`tools/DeclModules.lean` lists every external declaration that a declaration of `IndexK` refers
to directly (lines `DIRECT` of `audit/decl_modules.txt`): **101** — 81 theorems (6 PaperLib,
75 TauCeti) and 20 definitions/structures (2 PaperLib, 18 TauCeti). `Weil/ExternalCheck.lean`
and `Curve/ExternalCheck.lean` print the statements and definitions of the main ones; the
output appears in the build log.

**Used for `weilPoly`** (`Weil/Plane.lean`), as before:

    theorem MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible
        {F : Type*} [Field F] [Fintype F] {f : MvPolynomial (Fin 2) F}
        (hf : f.IsAbsolutelyIrreducible) :
        |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
          ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
            (f.totalDegree : ℝ) ^ 3

(`PaperLib/AlgebraicGeometry/LangWeilHypersurface/PlaneCurveBound.lean`), with
`isAbsolutelyIrreducible_iff`, `affineHypersurfaceCard_eq_natCard`,
`IsAbsolutelyIrreducible.totalDegree_pos`, `irreducible_of_irreducible_map`.

**Used for `curveCount`** (`Curve/`); `k` is the constant field, `F`, `F'` the function fields:

| external theorem | library, file | statement (as read) |
|---|---|---|
| `TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt` | PaperLib, `…/LangWeilHypersurface/FunctionFieldWeil.lean` | **Hasse–Weil**: `k` finite, `IsFunctionField k F`, `k` integrally closed in `F` ⇒ `\|#{P : Place k F \| P.degree = 1} - (#k + 1)\| ≤ 2 · genus k F · √#k` |
| `TauCeti.genus_le_finrank_sub_one_mul_finrank_sub_one` | TauCeti, `FunctionField/Consequences/RiemannInequality.lean` | **Riemann's inequality**: `k⟮x, z⟯ = ⊤`, `F` finite over `k⟮x⟯` ⇒ `genus k F ≤ ([F:k(x)] - 1)([F:k(z)] - 1)` |
| `TauCeti.two_mul_genus_sub_two_eq_of_pow_eq_of_gcd_ord_eq_one` | TauCeti, `FunctionField/Radical/Genus.lean` | **genus formula for Kummer extensions** (Stichtenoth 3.7.4): `F' = F(y)`, `y^n = u`, `n ≠ 0` in `k`, `k` exact in `F`, `gcd(n, ord_P u) = 1` for one place `P`, `n ∣ ord_Q u` outside `S` ⇒ `2g' - 2 = n(2g - 2) + Σ_{Q∈S} (n - gcd(n, ord_Q u)) deg Q` |
| `TauCeti.isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one` | same | same hypotheses ⇒ `k` is the exact constant field of `F'` |
| `Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one`, `Valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one` | TauCeti, `FieldTheory/Kummer/Extension.lean` | `gcd(n, ord a) = 1` ⇒ `X^n - a` irreducible, `[F(y):F] = n` |
| `TauCeti.Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord` | TauCeti, `FunctionField/Different/Radical.lean` | `n ∣ ord_P u` ⇒ the places over `P` are unramified |
| `TauCeti.Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one`, `TauCeti.Place.exists_restrict_eq_of_irreducible_map_residue` | TauCeti, `FunctionField/Place/Extension/Kummer.lean` | **Kummer's theorem**: places over `P` from the factors of the reduction of the minimal polynomial |
| `TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_le_finrank`, `TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree` | TauCeti, `FunctionField/Place/Extension/Fibre.lean`, `Degree.lean` | **fundamental inequality** `Σ e f ≤ [F':F]`; `deg P' = deg P · f` |
| `TauCeti.Place.sum_ord_mul_degree_le_finrank` | TauCeti, `FunctionField/Place/Zeros.lean` | degree of the zero divisor: `Σ_{P∈S} ord_P(x) deg P ≤ [F:k(x)]` |
| `TauCeti.Place.restrict_surjective_of_finiteDimensional` | TauCeti, `FunctionField/Place/Extension/Existence.lean` | every place of `F` has a place of `F'` above it |
| `TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C` | TauCeti, `FunctionField/Place/RatFunc/Basic.lean` | the rational places of `k(x)`: ∞ and `x = a` |
| `TauCeti.isFunctionField_of_aeval_eq_zero`, `TauCeti.isIntegrallyClosedIn_of_irreducible_map` | TauCeti, `FunctionField/PlaneCurve/` | `k(x,y)` with `g(x,y) = 0` is a function field; exact constants if `g` is absolutely irreducible |

The other 60 external theorems are small lemmas on these notions (`ord` of products and
inverses, `mem_integers_iff`, residue of `X` at `x = a`, …); all are in the `DIRECT` list.

**(a) Statements.** Read down to the definitions (source files, and the `#print` output of
`Curve/ExternalCheck.lean`):

* `TauCeti.IsFunctionField k F` (`FunctionField/Basic.lean`):
  `∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F` — an algebraic function field of one
  variable. The hypothesis "exact constant field" is Mathlib's `IsIntegrallyClosedIn k F`.
* `TauCeti.Place k F` (`Place/Basic.lean`): a valuation `F → ℤᵐ⁰` (Mathlib's `Valuation`) that is
  surjective and trivial on `k` — a normalized discrete valuation trivial on the constants;
  equal valuations give equal places. `integers` = its valuation ring, `ResidueField` = Mathlib's
  residue field of that local ring, `degree P = Module.finrank k P.ResidueField`,
  `ord P f = -log (v f)` (0 at `f = 0`).
* **rational places**: `{P : Place k F | P.degree = 1}`, counted with `Nat.card`.
* `restrict` (the place below): normalization of the restricted valuation;
  `ramificationIdx` = least positive order attained by the restricted valuation;
  `relativeDegree` = `finrank` of the residue field extension.
* `Divisor k F` = finitely supported `Place k F → ℤ`; `Divisor.degree D = Σ D(P) deg P`;
  `riemannRochSpace D = {f | ∀ P, v_P f ≤ exp (D P)}`; `Divisor.dim D = finrank k L(D)`.
* **genus**: `genus k F = sSup {(deg D + 1 - ℓ(D)).toNat | D}` (`RiemannRoch/Genus.lean`) —
  Stichtenoth, Definition 1.4.15. (Truncation to ℕ and `sSup` in ℕ are harmless for a function
  field with exact constant field; the theorems above carry these hypotheses.)
* `MvPolynomial.IsAbsolutelyIrreducible f`: `Irreducible (f.map (algebraMap k (AlgebraicClosure k)))`;
  `MvPolynomial.affineHypersurfaceCard F f = Fintype.card {x : σ → F // eval x f = 0}`.

These are the standard notions (Stichtenoth, *Algebraic Function Fields and Codes*, Ch. 1 and 3),
and the theorems say what their names say; in particular Hasse–Weil is stated for the number of
places of degree one of a function field with exact finite constant field and its genus.

More important than the reading: **the final statements contain no external notion.**
`Theorem1`, `IndexStmt`, `Theorem3Fun` and the notions in Theorem 3 are defined in `Defs.lean`,
`Index4/Defs.lean`, `Index4/Plane/Geom.lean`, whose import closure is Mathlib only
(`python tools/closure.py . IndexK.Index4.Plane.Geom`). Checked also on the terms
(`tools/DeclModules.lean`, lines `STATEMENT`): the statements of `theorem1_unconditional`,
`theorem3Fun_unconditional`, `theorem3_unconditional`, `theorem2`, `theorem3_small`, `propK2`,
`propK3` depend — following definitions through type and value, theorems through their type —
on 1,747 constants, all of them in Lean core, Batteries, Mathlib and these three files of
`IndexK`; none in TauCeti or PaperLib. Also `CurveCount`, `CurveBoundX` (`Curve/Defs.lean`)
import Mathlib and `IndexK/Defs.lean` only. So places, genus and function fields occur only
inside proof terms: a wrong *definition* in the external libraries could not change the meaning
of Theorems 1–3; what is trusted is the Lean kernel and the axiom list.

**(b) No `sorry`, axiom, etc.**

* `#print axioms` of `theorem1_unconditional`, `theorem3_unconditional`,
  `theorem3Fun_unconditional`, `curveBoundX`, `curveCount`, `weilPoly`, `theorem1'`, `theorem3'`
  and of the external theorems printed by the two `ExternalCheck` files: `[propext, Classical.choice, Quot.sound]`
  (build log).
* Source search over the 1,142 external files in the import closure (13 PaperLib + 1,129 TauCeti,
  306,529 lines) with word-boundary patterns (`tools/srcscan.py`, output
  `audit/source_scan.txt`): `sorry` 0, `sorryAx` 0, `native_decide` 0, `decide +native` 0,
  `implemented_by` 0, `extern` 0, `unsafe` 0, `ofReduceBool`/`reduceBool` 0, `trustCompiler` 0,
  `skipKernelTC` and `set_option debug.*`/`bootstrap.*` 0, `addDecl`/`modifyEnv`/`setEnv` 0,
  `run_cmd`/`run_meta`/`run_elab` 0, `initialize` 0, `csimp` 0, `elab`/`macro`/`syntax`
  commands 0, `megatheorem` 0. The words `axiom` (10 lines), `opaque` (10), `partial` (224),
  `admit` (16) occur only in comments and docstrings ("Dedekind axiom", "partial derivative",
  "admit a basis", …); `notation` occurs as 20 `local notation` abbreviations in TauCeti
  category-theory files (none a redefinition of standard notation) and 20 times in comments;
  `attribute` commands are `[local instance]`, `[instance]`, `[simp]`, `[to_dual]`,
  `[to_additive existing]`.
* Traversal of the proof terms themselves (`tools/DeclModules.lean`, output
  `audit/decl_modules.txt`): from `theorem1_unconditional`, `theorem3Fun_unconditional`,
  `theorem3_unconditional`, `curveCount`, `curveBoundX`, `weilPoly`, `theorem1'`, `theorem3'`,
  `theorem2`, `theorem3_small`, `propK2`, `propK3` one reaches 100,035 constants; the only axioms
  among them are `propext`, `Classical.choice`, `Quot.sound`. The constants outside Lean core
  and Mathlib lie in 98 modules of `IndexK`, 7 of PaperLib and 257 of TauCeti
  (`audit/decl_external_modules.txt`); the other 6 + 872 imported external modules contribute
  no declaration to these theorems.
* Kernel replay with the toolchain's `leanchecker` (it re-checks the declarations of a compiled
  module in the Lean kernel, independently of the elaborator run that produced it):
  all 264 external modules that contain a declaration used by the theorems (7 PaperLib +
  257 TauCeti), the 24 modules of `IndexK.Curve` and `IndexK.Weil.Plane`, `IndexK.Theorems` were
  replayed, every one with exit code 0 (`audit/replay.log`, list `audit/replay_list.txt`, script
  `tools/replay.py`, count by `tools/coverage.sh`). 249 of the 264 had been replayed in the
  earlier run of the same day and were not repeated (their `.olean` files are unchanged: no
  external `.olean` other than the 27 new TauCeti modules was written since); the 15 new
  contributing modules, the other new TauCeti modules and the `IndexK` modules were replayed
  now. Of the whole import closure 380 of the 1,142 external modules were replayed (all 13 of
  PaperLib); the remaining 762 TauCeti modules contribute no declaration and were not replayed —
  the machine was busy and one module costs one to three minutes.

**(c) Things to know (not hidden).**

* Both libraries are AI-written. The README of formal-papers says so and says "we expect there to
  be mistakes in the formalization process" — about statements, not about kernel-checked proofs;
  see (a) for why that does not touch this project.
* PaperLib as a whole **does contain axioms**: "megatheorems", literature results stated with a
  private backing axiom (227 files under `PaperLib/` mention `megatheorem`; 11 `axiom`
  declarations at this commit). None of the 13 imported modules contains or uses one: the source
  search above, the traversal of the proof terms and `#print axioms` (which lists private axioms
  too) agree. The set of imported PaperLib modules is the same as before `Curve/` was added.
  Anyone who extends the use of PaperLib must repeat this check.
* TauCeti's README: "implemented and maintained by AI contributors, subject to adversarial
  review", incubated by the Lean FRO and the Mathlib Initiative; its CI has an axiom audit.
* The PaperLib commit is the head of `main` on 2026-12-24, not a release tag.
* In this workspace the package folders were filled without Lake's own clone: `mathlib` (with its
  compiled files) and `TauCeti` (shallow clone of tag v4.37.0, with `.olean` files compiled from
  source) were copied from another local workspace, `PaperLib` is a blob-less clone checked out
  at the commit. `lake update` accepted all three (same URLs and hashes), and Lake accepted the
  TauCeti build traces (it rebuilt none of the 1,102 copied modules; the 27 new ones it compiled
  from source here). A build from an empty folder through GitHub alone was not run (several GB
  of download).

## Build

Done on 2026-12-25, after deleting the build outputs of this project: `lake build` (default
target `IndexK` = `Main`, `Index4.Main`, `Weil.Plane`, `Weil.ExternalCheck`, `Theorems`,
`Curve.ExternalCheck`, `Curve.Theorems`) ended in one run with
"Build completed successfully (20937 jobs)", exit code 0, no error, no `sorry` warning. Lake
compiled the 101 modules of `IndexK`; Mathlib (cache), the 13 PaperLib modules and the 1,129
TauCeti modules (compiled from source earlier, see (c)) were taken as they were. All 103
`#print axioms` lines of the output list only `propext`, `Classical.choice`, `Quot.sound`.
The file `Index4/IrrW/Weil.lean` (second proof of one case of Proposition 24, not imported by
anything) was built separately, successfully.

Lake prints one warning per file, "imports `Mathlib` … designed for use with the module system";
the files of `IndexK/` are ordinary (non-`module`) files, which is allowed.

---

# Details (file names relative to `IndexK/`)

## Theorem 1: machine-checked parts

| paper | Lean theorem | file | hypotheses of the Lean theorem |
|---|---|---|---|
| Lemma 4 (square) | `Sq.lemmaSquare : LemmaSquare p k e` | `Square.lean` | none |
| Lemma 5 (dual) | `Sq.lemmaDual : LemmaDual p k e` | `Square.lean` | none |
| Lemma 6 (a)–(d) | `IncP.lemmaInc : LemmaInc F` | `Inc.lean`, `Inc/` | none |
| Lemma 7 (resultant) | `ResP.lemmaRes : LemmaRes F` | `Res.lean` | none |
| Lemma 8 (W) | `LW.lemmaW : LemmaW p` | `LemmaW.lean` | `WeilPoly p` |
| Lemma 10 (lines) | `lemmaL : LemmaL p k e` | `LemmaL.lean`, `LemmaL/` | `LemmaW p` |
| Lemma 12 (hyperbolas) | `lemmaH : LemmaH p k e` | `LemmaH.lean`, `LemmaH/` | `LemmaW p` |
| Lemma 13 (curves) | `lemmaX : LemmaX p k e` | `LemmaX.lean`, `LemmaX/` | `CurveWeil p`, `LemmaRes` over the algebraic closure |
| Lemma 13, form used in §6, other proof | `curveBoundX : CurveBoundX p k` | `Curve/Main.lean`, `Curve/` | none |
| Lemma 14 (binary forms, z = 1), Lemma 15 (structure) | `St.lemmaStruct : LemmaStruct F` | `Struct.lean`, `Struct/` | `LemmaInc F` |
| Proposition 17 | `PS.propS : PropS p k e` | `PropS.lean`, `PropS/` | `LemmaDual`, `LemmaInc`, `LemmaStruct` |
| §6, factors of Ψ | `Fac.lemmaFactor : LemmaFactor p` | `Factor.lean` | `LemmaRes` over the algebraic closure |
| §6, final inequality | `Fin.theorem1_of_lemmas` | `Final.lean`, `Final/` | `PropS`, `LemmaL`, `LemmaH`, `LemmaX`, `LemmaFactor` |
| **Theorem 1** | `theorem1` | `Main.lean` | `WeilPoly p`, `CurveWeil p` |
| **Theorem 1** | `theorem1_unconditional` | `Curve/Theorems.lean` | none |

`WeilPoly p` in this table is supplied by `Weil.weilPoly p`. All intermediate statements are in
`IndexK/Defs.lean`. The Lean statements hold in the generality of the paper: Lemmas 10, 12, 13
for all k ≥ 2 and all primes p = ke+1; Proposition 17 for k ≥ 3, e ≥ 4k(k-1).
Lemma 7 (resultant bound) is proved from Mathlib's resultants.

`Theorem1 p k` reads: for `3 ≤ k`, `k ∣ p - 1`, `k^10 < p` and `f : ZMod p → ZMod p`, if
`x ↦ f x - c * x` is bijective for `c = 0` and for every `c` with `c ^ ((p-1)/k) = 1`, then
`∃ a b, ∀ x, f x = a * x + b`. `IndexStmt p k` (in `Index4/Defs.lean`) is the same without
`3 ≤ k` and `k^10 < p`.

## `weilPoly`: proof (files in `IndexK/Weil/`)

| step | Lean | file | depends on |
|---|---|---|---|
| point count of `y^m = g(x)`, `Y^m - g` irreducible over the closure: `|N - q| ≤ (D-1)(D-2)√q + D³`, `D = max(m, deg g)`, all finite fields | `planeKummer : PlaneKummer` | `Plane.lean` | **external**: `MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible` |
| twist averaging: `|Σ ψ(g(x))| ≤ max_b |N_b - q|` | `twist_bound` | `Twist.lean` | Mathlib |
| `Y^M - g` irreducible over an algebraically closed field if `g` is no ℓ-th power (ℓ ∣ M prime); descent of ℓ-th roots to `F_p` | `kummerPoly_irreducible`, `exists_pow_eq_of_map_eq_pow` | `KummerIrred.lean` | Mathlib |
| weak bound over every finite extension of `F_p` | `weakBound : PlaneKummer → WeakBound p` | `Weak.lean` | Mathlib |
| L-function is a polynomial of degree ≤ d-1: `S_K = -Σ ω^[K:F_p]`, at most d-1 numbers ω | `lRoots : LRoots p` | `LFun.lean`, `LFun/` | Mathlib |
| bounded power sums ⇒ `|ω| ≤ r` | `powerSumBound` | `PowerSum.lean` | Mathlib |
| assembly | `weilPoly_of : WeakBound p → LRoots p → WeilPoly p` | `Assemble.lean` | Mathlib |
| **`WeilPoly p`** | `weilPoly` | `Plane.lean` | all of the above |

## `curveBoundX`: proof (files in `IndexK/Curve/`)

| step | Lean | file | depends on |
|---|---|---|---|
| statements | `InC`, `errOne`, `errTwo`, `CurveCount`, `CurveBoundX` | `Defs.lean` | Mathlib, `IndexK/Defs.lean` |
| model of the curve: K = Frac(F[x,y]/Ψ) is a function field with exact constants, [K:F(x)] = β, [K:F(y)] = α, g ≤ (α-1)(β-1); over a good point exactly one rational place; a place R with ord_R(y-y_P) = 1 at which x-x_P and x-c are units | `Curve.exists_model` | `Model.lean`, `Model/` | **external**: plane curve function fields, Riemann's inequality, Kummer's theorem |
| Kummer cover K' = K(z), z^k = u, ord_R u = 1: exact constants, degree k, 2g'-2 ≤ k(2g-2) + (k-1) Σ_{Q∈S} deg Q; k or 0 rational places over a rational place where u is a unit (according to u(Q) ∈ C), at most k in general; unramified where u is a unit | `Curve.exists_kummer` | `Kummer.lean`, `Kummer/` | **external**: genus formula for Kummer extensions, Kummer's theorem, fundamental inequality |
| point counts | `count_one`, `count_two`, `curveCount : CurveCount p k` | `Count.lean`, `Count/` | **external**: Hasse–Weil for function fields |
| second moment argument | `curveBoundX_of_count : CurveCount p k → CurveBoundX p k` | `LemmaX.lean`, `LemmaX/` | Mathlib, `IndexK/LemmaX/Part1, Part2`, `Res.lean` |
| **`CurveBoundX p k`** | `curveBoundX` | `Main.lean` | all of the above |
| Theorems 1 and 3 | `theorem1_unconditional`, `theorem3Fun_unconditional`, `theorem3_unconditional` | `Theorems.lean` | the lemmas of the table of Theorem 1, `curveBoundX`, `weilPoly` |

## Statement of Theorem 3 in Lean

`theorem3_small {P L} [Membership P L] [Configuration.ProjectivePlane P L] [Finite P] [Finite L]
(p) [Fact p.Prime] (hp : ProjectivePlane.order P L = p) (P₀ : P) (ℓ B : L) (hP : P₀ ∈ ℓ)
(hT : Nat.card (Plane.centralCollineations P₀ ℓ) = p) (hB : P₀ ∉ B)
(H : Subgroup (Equiv.Perm P × Equiv.Perm L)) (hH : H ≤ Plane.centralCollineations P₀ B)
(hk : (p - 1) / Nat.card H ≤ 4) :
∃ (π : P ≃ ℙ (ZMod p) (Fin 3 → ZMod p)) (Λ : L ≃ ℙ (ZMod p) (Fin 3 → ZMod p)), ∀ S m, π S ∈ Λ m ↔ S ∈ m`

* plane: Mathlib's `Configuration.ProjectivePlane`; collineation: a pair of permutations of points
  and lines preserving incidence (`Plane.collineations`); `Plane.centralCollineations c a`: those
  fixing every point of `a` and every line through `c` (elations if `c ∈ a`, homologies if not);
* (P₀,ℓ)-transitive: the group of (P₀,ℓ)-elations has `p` elements;
* Desarguesian: incidence-preserving bijections onto PG(2,p) = Mathlib's `Configuration.ofField`
  instance on `ℙ (ZMod p) (Fin 3 → ZMod p)` (incidence: dot product zero).
The whole of §10 (`sec:plane`; coordinates, regularity of the elation group, θ, the family 𝓕, the isomorphism)
is machine-checked; p = 2 needs no separate treatment.

## Machine-checked parts (files in `IndexK/Index4/`)

| paper | Lean theorem | file |
|---|---|---|
| Lemma 4 for k ≥ 2 | `SqE.lemmaSquare2` | `SqE.lean` |
| Lemma 19 | `Tools.lemmaF` | `Tools.lean` |
| Lemma 20 | `C1.lemmaC1` | `C1.lean`, `C1/` |
| factorization G(y)Φ; bidegree (1,1) = line or hyperbola | `Tools.lemmaFac1`, `Tools.lemmaBridge` | `Tools.lean` |
| Lemma 21 (1), (2) | `A12.lemmaA12` | `A12.lean`, `A12/` |
| Lemma 21 (3), statement (∗) | `Hyp.lemmaA3`, `Hyp.star` | `Hyp.lean` |
| Lemma 21 (4) | not needed: replaced by Lemma 25, statement on lines | |
| Lemma 22 | `LB.lemmaB` | `LB.lean` |
| Lemma 23 (quartic) | `IrrW.quartic` | `IrrW/Quartic.lean` |
| Proposition 24: up to (7.2) | `Red.propTwoRed` | `Red.lean`, `Red/` |
| Proposition 24: II-a, w = 1 and w ≥ 3 | `IrrA.propTwoIrrA` | `IrrA.lean` |
| Proposition 24: II-a, w = 2 | `IrrW.propTwoIrrW` | `IrrW.lean`, `IrrW/` |
| Proposition 24: II-b | `IIb.propTwoIIb` | `IIb.lean`, `IIb/` |
| Proposition 24 | `propTwo` | `Main.lean` |
| Lemma 25 (1), (2), lines | `SqE.lemmaE` | `SqE.lean` |
| Lemma 26 (two lines) | `T1.lemmaT1` | `T1.lean`, `T1/` |
| Lemma 27 (line and hyperbola) | `T2.lemmaT2` | `T2.lean` |
| Theorem 2, p ≥ 17 | `thm2Big` | `Main.lean` |
| Theorem 2, p = 5 (the paper's argument, no `decide`) | `K2.thm2P5` | `K2.lean` |
| Theorem 2, p = 13 (Appendix A) | `P13.thm2P13` | `P13.lean` |
| Proposition 28, 29 | `K2.propK2`, `K3.propK3` | `K2.lean`, `K3.lean` |
| Theorem 3 (§10) | `Plane.theorem3Fun`, `Plane.theorem3` | `Plane.lean`, `Plane/` |

p = 13: the two trees of Appendix A (26 rows each) are written out in `P13.lean`; a Bool-valued
checker verifies for each row that the line has slope in D, contains no point of Σ, and that the
listed points are exactly the allowed points of the line; `check2`, `check4` are proved by
`decide +kernel` (evaluation in the kernel; no `native_decide`, no `ofReduceBool` axiom). The
soundness of the checker and the normalization (translation, scaling by C, the map
(x,y) ↦ (2y,2x)) are ordinary proofs. All 52 rows are accepted.

## Not done

- `CurveWeil p` (Theorem 9, Perel'muter) is not proved. It is not needed for Theorems 1–3; only
  the kept conditional theorems `lemmaX`, `theorem1'`, `theorem3'` use it.
- The sharper bound of Remark 14(b), with the constant 2αβ(k-1)².
- Lemma 25 (3), Lemma 30 and Proposition 31 (§9).
- The paper's statement "C is the subgroup of index k" is used through `{c : c^((p-1)/k) = 1}`;
  the equality with `{t^k}` is not a separate Lean theorem.
