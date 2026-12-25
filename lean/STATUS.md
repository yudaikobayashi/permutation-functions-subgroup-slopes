# Lean formalization — status

Last update: 2026-12-25. Lean 4 v4.37.0, Mathlib v4.37.0, plus two external libraries (below).

## Result

All in one Lake project, `lake build` of the default target `IndexK`; every `#print axioms` gives
`[propext, Classical.choice, Quot.sound]`; no `sorry`, `native_decide`, added axiom,
`implemented_by` or `extern` in `IndexK/`.

| paper | Lean theorem (file) | hypotheses | uses the external libraries |
|---|---|---|---|
| **Theorem 1** (k ≥ 3, p > k^10) | `IndexK.theorem1' (p k) (CW : CurveWeil p) : Theorem1 p k` (`Theorems.lean`) | `CurveWeil p` only | yes (through `weilPoly`) |
| **Theorem 2** (index 4, all p) | `IndexK.theorem2 (p) : IndexStmt p 4` (`Index4/Main.lean`) | none | no |
| Propositions 28, 29 (index 2, 3) | `IndexK.propK2`, `IndexK.propK3` | none | no |
| **Theorem 3**, k ≤ 4 | `IndexK.theorem3_small` (`Index4/Main.lean`) | none | no |
| **Theorem 3**, all cases (k ≤ 4 or p > k^10) | `IndexK.theorem3'` (`Theorems.lean`); on functions: `theorem3Fun'` | `CurveWeil p` only (used for k ≥ 5) | yes (for k ≥ 5) |
| Weil's bound, polynomial argument (Lidl–Niederreiter 5.41, prime field) | `IndexK.Weil.weilPoly (p) : WeilPoly p` (`Weil/Plane.lean`) | none | yes |

`theorem1 (W : WeilPoly p) (CW : CurveWeil p)` and `theorem3 (W) (CW)` of the earlier version are
kept unchanged in `Main.lean`, `Index4/Main.lean`; the primed theorems are these applied to
`Weil.weilPoly p`.

So three levels:

1. **No hypothesis, Mathlib only**: Theorem 2, Propositions 28 and 29, Theorem 3 for k ≤ 4, and
   every lemma of the tables below except those listed in 2 and 3.
2. **No hypothesis, but the proof uses the external libraries**: `weilPoly`, hence Lemma 8
   (`LW.lemmaW p (Weil.weilPoly p)`), Lemmas 10 and 12.
3. **Hypothesis `CurveWeil p`** (assumed, not proved): Lemma 13, Theorem 1, Theorem 3 for k ≥ 5.

### The remaining hypothesis `CurveWeil p`

Defined in `IndexK/Defs.lean` (unchanged). For absolutely irreducible Ψ of bidegree (α,β),
α ≥ 2, β ≥ 1, α,β < p: there are a finite set 𝒬 and a map `pt` from 𝒬 to the F_p-points of
Ψ = 0 with (1) `|𝒬| ≤ p+1+2(α-1)(β-1)√p`; (2) exactly one element of 𝒬 over each good point;
(3) for χ ≠ 1 and good points P, P' with different x- and y-coordinates, not (α = 2 and
Ψ(x_{P'}, y_P) = 0): `‖Σ_{Q∈𝒬} χ(y-y_P) conj χ(x-x_P) conj χ(y-y_{P'}) χ(x-x_{P'})‖ ≤ 2αβ√p+α+β`.
Source: Theorem 9 of the paper (Perel'muter 1969, Theorem 1, and Hasse–Weil), Castelnuovo's
inequality, and the standard facts on places of the function field of a plane curve. The
derivation of `CurveWeil` from Theorem 9 is on paper only.

## External dependencies and how they are pinned

`lakefile.toml` requires three packages by git URL and **full commit hash**; `lake-manifest.json`
records the same hashes (and those of Mathlib's own dependencies).

| package | repository | commit | tag | license |
|---|---|---|---|---|
| mathlib | github.com/leanprover-community/mathlib4 | `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` | v4.37.0 | Apache-2.0 |
| TauCeti | github.com/TauCetiProject/TauCeti | `8da081f38942c3b2b4930ac863f772106d6ef9d8` (2026-12-16) | v4.37.0 | Apache-2.0 |
| PaperLib | github.com/google-deepmind/formal-papers | `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7` (2026-12-24, branch main, 37 commits after its tag v4.37.0) | — | Apache-2.0 |

Method chosen: **`require` with pinned commits; nothing is copied into this project.** Reason:
the upstream `lakefile.toml` of formal-papers (package name `PaperLib`) can be required as it is —
it requires Mathlib `v4.37.0` and TauCeti `v4.37.0`, the same commits as above, and Lake builds
only the imported modules (13 of PaperLib, 1,102 of TauCeti; list:
`audit/external_modules.txt`, made by `tools/closure.py`). With the upstream lakefile the 13 PaperLib modules
compile under its own options, including `warningAsError = true`.

Licenses were read in the checked-out files: `.lake/packages/PaperLib/LICENSE` and
`.lake/packages/TauCeti/LICENSE` are the Apache License 2.0 text (202 and 201 lines, appendix
unfilled); the source files carry "Copyright (c) 2026 The PaperLib contributors" / "The Tau Ceti
contributors … Released under Apache 2.0 license". Nothing of them is redistributed here.

Cost for someone who builds from the lakefile alone: Lake clones both repositories in full
(GitHub reports about 1.5 GB and 1.7 GB; the formal-papers working tree is 3.2 GB) and compiles
the 1,102 TauCeti modules (about 1 h on 16 threads), unless TauCeti's own cache service is used.

## The external theorem

Only one external declaration is used, in `Weil/Plane.lean`:

    theorem MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible
        {F : Type*} [Field F] [Fintype F] {f : MvPolynomial (Fin 2) F}
        (hf : f.IsAbsolutelyIrreducible) :
        |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
          ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
            (f.totalDegree : ℝ) ^ 3

(`PaperLib/AlgebraicGeometry/LangWeilHypersurface/PlaneCurveBound.lean`, line 906), together with
the two unfolding lemmas `isAbsolutelyIrreducible_iff`, `affineHypersurfaceCard_eq_natCard` and
`IsAbsolutelyIrreducible.totalDegree_pos`.

**(a) Statement.** Read down to the definitions:

* `MvPolynomial.IsAbsolutelyIrreducible f` (`AbsoluteIrreducibility.lean`, line 101): a class with
  the single field `Irreducible (f.map (algebraMap k (AlgebraicClosure k)))` — irreducible over
  Mathlib's algebraic closure.
* `MvPolynomial.affineHypersurfaceCard F f` (`AffineHypersurface.lean`, line 78):
  `Fintype.card {x : σ → F // eval x f = 0}` — the number of F-rational zeros in F^σ.
* everything else (`MvPolynomial (Fin 2) F`, `totalDegree`, `Fintype.card`, `Real.sqrt`) is
  Mathlib's.

So it says: for a finite field F with q elements and f ∈ F[X₀,X₁] irreducible over the algebraic
closure, of total degree d, the number N of affine F-points of f = 0 satisfies
|N − q| ≤ (d−1)(d−2)√q + d³. This is the intended statement (Hasse–Weil for the affine plane
curve with a generous d³ for points at infinity and singular points); no object of TauCeti or
PaperLib other than the two definitions above occurs in it. `Weil/ExternalCheck.lean` restates
it with Mathlib's notions only (`IndexK.Weil.planeCurveBound_mathlibForm`) and prints the
definitions; the output appears in the build log.

More important than the reading: the statements of this project (`WeilPoly`, `PlaneKummer`,
`Theorem1`, …) are defined in files that import Mathlib only. The external libraries enter only
through a proof term, so a wrong *definition* in them could not change the meaning of
`weilPoly : WeilPoly p` or `theorem1'`; what is trusted is the Lean kernel and the axiom list.

**(b) No `sorry`, axiom, etc.**

* `#print axioms` of the external theorem, of `planeCurveBound_mathlibForm`, `planeKummer`,
  `weilPoly`, `theorem1'`, `theorem3'`: `[propext, Classical.choice, Quot.sound]`.
* Source search over the 1,115 external files in the import closure (13 PaperLib + 1,102 TauCeti,
  301,240 lines) with word-boundary patterns: `sorry` 0, `native_decide` 0, `decide +native` 0,
  `implemented_by` 0, `unsafe` 0, `ofReduceBool`/`reduceBool` 0, `trustCompiler` 0,
  `skipKernelTC` and `set_option debug.*`/`bootstrap.*` 0, `addDecl`/`modifyEnv`/`setEnv` 0,
  `run_cmd`/`run_meta`/`run_elab` 0, `initialize` 0, `csimp` 0, `elab`/`macro`/`syntax`
  commands 0, `megatheorem` 0. The words `axiom` (10 lines), `extern` (17, all "external"),
  `opaque` (10), `partial` (223) occur only in comments and docstrings ("Dedekind axiom",
  "partial derivative", …); `notation` occurs as 20 `local notation` abbreviations in 5 TauCeti
  category-theory files, none of them a redefinition of standard notation.
* Traversal of the proof terms themselves (`tools/DeclModules.lean`, output
  `audit/decl_modules.txt`): from `weilPoly`, `theorem1'`, `theorem3'`, `theorem2`,
  `theorem3_small`, `propK2`, `propK3` one reaches 99,573 constants; the only axioms among them
  are `propext`, `Classical.choice`, `Quot.sound`. The constants outside Lean core and Mathlib
  lie in 75 modules of `IndexK`, 7 of PaperLib and 242 of TauCeti
  (`audit/decl_external_modules.txt`); the other 6 + 860 imported external modules contribute
  no declaration to these theorems.
* Kernel replay with the toolchain's `leanchecker` (it re-checks the declarations of a compiled
  module in the Lean kernel, independently of the elaborator run that produced it): all 249
  external modules that contain a declaration used by the theorems (7 PaperLib + 242 TauCeti),
  and `IndexK.Weil.Plane`, `IndexK.Theorems`, were replayed, every one with exit code 0
  (`audit/replay.log`, script `tools/replay.py`, count by `tools/coverage.sh`). Of the whole
  import closure 348 of the 1,115 external modules were replayed (all 13 of PaperLib); the
  remaining 767 TauCeti modules contribute no declaration and were not replayed — the machine
  was busy and one module costs about 35 s of CPU.

**(c) Things to know (not hidden).**

* Both libraries are AI-written. The README of formal-papers says so and says "we expect there to
  be mistakes in the formalization process" — about statements, not about kernel-checked proofs;
  see (a) for why that does not touch this project.
* PaperLib as a whole **does contain axioms**: "megatheorems", literature results stated with a
  private backing axiom (294 files mention `megatheorem`; 11 `axiom` declarations at this
  commit). None of the 13 imported modules contains or uses one: the source search above and
  `#print axioms` (which lists private axioms too) agree. Anyone who extends the use of PaperLib
  must repeat this check.
* TauCeti's README: "implemented and maintained by AI contributors, subject to adversarial
  review", incubated by the Lean FRO and the Mathlib Initiative; its CI has an axiom audit.
* The PaperLib commit is the head of `main` on 2026-12-24, not a release tag.
* On the machine where the build was made, the package folders were not filled by Lake's own
  clone: copies of the same commits were used, with TauCeti already compiled from source.
  `lake update` accepted all three (same URLs and hashes) and Lake accepted the TauCeti build
  traces. A build from an empty folder through GitHub alone was not run (several GB of download).

## Build

Done on 2026-12-25, after deleting the build outputs of this project and of the PaperLib package:
`lake build` (default target `IndexK` = `Main`, `Index4.Main`, `Weil.Plane`,
`Weil.ExternalCheck`, `Theorems`) ended in one run with
"Build completed successfully (20835 jobs)", exit code 0, no error, no `sorry` warning. Lake
compiled the 77 modules of `IndexK` and the 13 of PaperLib; Mathlib (cache) and the 1,102 TauCeti
modules (compiled from source earlier, see (c)) were taken as they were. All 64 `#print axioms`
lines of the output list only `propext`, `Classical.choice`, `Quot.sound`. The file
`Index4/IrrW/Weil.lean` (second proof of one case of Proposition 24, not imported by anything)
was built separately, successfully.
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
| Lemma 14 (binary forms, z = 1), Lemma 15 (structure) | `St.lemmaStruct : LemmaStruct F` | `Struct.lean`, `Struct/` | `LemmaInc F` |
| Proposition 17 | `PS.propS : PropS p k e` | `PropS.lean`, `PropS/` | `LemmaDual`, `LemmaInc`, `LemmaStruct` |
| §6, factors of Ψ | `Fac.lemmaFactor : LemmaFactor p` | `Factor.lean` | `LemmaRes` over the algebraic closure |
| §6, final inequality | `Fin.theorem1_of_lemmas` | `Final.lean`, `Final/` | `PropS`, `LemmaL`, `LemmaH`, `LemmaX`, `LemmaFactor` |
| **Theorem 1** | `theorem1` | `Main.lean` | `WeilPoly p`, `CurveWeil p` |

`WeilPoly p` in this table is now supplied by `Weil.weilPoly p`. All intermediate statements are in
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

- `CurveWeil p` is not proved: Theorem 9 (Perel'muter), Castelnuovo's inequality and the place
  theory behind it. The external libraries have Hasse–Weil for function fields, Kummer
  extensions and the Hurwitz formula, but no character sums along curves.
- Lemma 25 (3), Lemma 30 and Proposition 31 (§9 of the sixth version of main.tex).
- The paper's statement "C is the subgroup of index k" is used through `{c : c^((p-1)/k) = 1}`;
  the equality with `{t^k}` is not a separate Lean theorem.
