# Lean formalization of Theorem 1 — status

Last update: 2026-12-25.

**Result.** `IndexK.theorem1 (p k : ℕ) [Fact p.Prime] (W : WeilPoly p) (CW : CurveWeil p) : Theorem1 p k`
in `IndexK/Main.lean` compiles, and `#print axioms IndexK.theorem1` gives
`[propext, Classical.choice, Quot.sound]`. No `sorry`, `native_decide` or added axiom anywhere
(about 6,750 lines of Lean, Lean 4 v4.37.0-rc1 + Mathlib of the same tag).

So Theorem 1 of the paper is machine-checked **relative to the two external hypotheses below**.

`Theorem1 p k` reads: for `3 ≤ k`, `k ∣ p - 1`, `k^10 < p` and `f : ZMod p → ZMod p`, if
`x ↦ f x - c * x` is bijective for `c = 0` and for every `c` with `c ^ ((p-1)/k) = 1`, then
`∃ a b, ∀ x, f x = a * x + b`. (The set `{c : c^((p-1)/k) = 1}` is the paper's `C`.)

## How it was checked

Every file was compiled with `lean` directly after the last change of `Defs.lean`, in dependency order, ending with `Main.lean`.
A full `lake build` from scratch is the last confirmation; see the line "lake build" at the end.

## Hypotheses (assumed, not proved here)

| name | content | source |
|---|---|---|
| `WeilPoly p` | χ a multiplicative character of `F_p` of order m > 1, f monic of positive degree, not an m-th power, d = number of distinct roots of f in the algebraic closure, a ∈ F_p: `‖Σ_c χ(a f(c))‖ ≤ (d-1)√p` | Lidl–Niederreiter, *Finite Fields*, Theorem 5.41, prime field case |
| `CurveWeil p` | for absolutely irreducible Ψ of bidegree (α,β), α ≥ 2, β ≥ 1, α,β < p: there are a finite set 𝒬 and a map `pt` from 𝒬 to the F_p-points of Ψ = 0 with (1) `|𝒬| ≤ p+1+2(α-1)(β-1)√p`; (2) exactly one element of 𝒬 over each good point (a point P of the curve such that Ψ(x, y_P) has degree α and simple roots); (3) for χ ≠ 1 and good points P, P' with different x- and y-coordinates, not (α = 2 and Ψ(x_{P'}, y_P) = 0): `‖Σ_{Q∈𝒬} χ(y-y_P) conj χ(x-x_P) conj χ(y-y_{P'}) χ(x-x_{P'})‖ ≤ 2αβ√p+α+β` | Theorem 9 of the paper (Perel'muter 1969, Theorem 1, and the Hasse–Weil bound), Castelnuovo's inequality g ≤ (α-1)(β-1), and the standard facts on places of the function field of a plane curve |

`CurveWeil` is larger than Theorem 9: it contains the algebraic-geometry part of the proof of
Lemma 13 (its first paragraph, the "standard fact", and the count of zeros and poles of
`g_{P,P'}` in the paragraph "A matrix"). That derivation, from Theorem 9 to `CurveWeil`, is on
paper only; Mathlib has no function fields of curves with places and genus to state Theorem 9
itself. Everything else in the proof of Lemma 13 is machine-checked.

Lemma 7 (resultant bound) did not need to be assumed: it is proved from Mathlib's resultants.

## Machine-checked parts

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

All intermediate statements are in `IndexK/Defs.lean`; `Main.lean` discharges every one of them,
so only `WeilPoly p` and `CurveWeil p` remain.

The Lean statements hold in the generality of the paper: Lemmas 10, 12, 13 for all k ≥ 2 and all
primes p = ke+1; Proposition 17 for k ≥ 3, e ≥ 4k(k-1).

## Not done

- Theorem 2 (index 4) and Theorem 3 (planes) are not formalized.
- Theorem 9 itself, Castelnuovo's inequality and the place theory behind `CurveWeil`; Theorem 5.41
  of Lidl–Niederreiter behind `WeilPoly`.
- The paper's statement "C is the subgroup of index k" is used through `{c : c^((p-1)/k) = 1}`
  (the paper's first definition of C); the equality with `{t^k}` is not a separate Lean theorem
  (the fibres of t ↦ t^k are counted inside `LemmaL/Part1.lean`).

## lake build

Done: a full `lake build` of the default target `IndexK` (which imports `Main`) from scratch ended with "Build completed successfully (18353 jobs)", no errors, no `sorry` warning. Every `#print axioms` line of the build output lists only `propext`, `Classical.choice`, `Quot.sound`.

---

# Second round: Theorem 2, the propositions for k = 2, 3, and Theorem 3 — status

Last update: 2026-12-25. Numbering of the sixth version of main.tex (Lemma 23 = `lem:quartic`,
Proposition 24 = `prop:two`, Lemma 25 = `lem:E`, 26 = `lem:T1`, 27 = `lem:T2`,
Proposition 28 = `prop:k2`, 29 = `prop:k3`).

**Result.** In `IndexK/Index4/Main.lean`, all with `#print axioms` =
`[propext, Classical.choice, Quot.sound]`, no `sorry`, no `native_decide`, no added axiom:

| paper | Lean theorem | hypotheses |
|---|---|---|
| **Theorem 2** (index 4, every prime p ≡ 1 mod 4) | `IndexK.theorem2 (p) : IndexStmt p 4` | **none** |
| **Proposition 28** (index 2) | `IndexK.propK2 (p) : IndexStmt p 2` | **none** |
| **Proposition 29** (index 3) | `IndexK.propK3 (p) : IndexStmt p 3` | **none** |
| **Theorem 3**, k ≤ 4 | `IndexK.theorem3_small` | **none** |
| **Theorem 3**, all cases (k ≤ 4 or p > k^10) | `IndexK.theorem3` | `WeilPoly p`, `CurveWeil p` (through Theorem 1, used only for k ≥ 5) |
| Theorem 3 as a statement on functions | `theorem3Fun_small`, `theorem3Fun` | none / the same two |

`IndexStmt p k` (in `Index4/Defs.lean`): if `k ∣ p - 1` and `x ↦ f x - c * x` is bijective for
`c = 0` and every `c` with `c ^ ((p-1)/k) = 1`, then `∃ a b, ∀ x, f x = a * x + b`.

Theorem 2 no longer uses Weil's bound: case II-a, w = 2 of Proposition 24 is formalized in the
new form (Lemma 23, `IrrW.quartic`). The earlier proof with `LemmaW p` is kept as an independent
second proof in `Index4/IrrW/Weil.lean` (`propTwoIrrW_of_lemmaW`), not used by `Main`.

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

## Not done (second round)

- Lemma 25 (3), Lemma 30 and Proposition 31 (§9 of the sixth version, added during this round).
- Theorem 3 for k ≥ 5 depends on Theorem 1, hence on `WeilPoly p` and `CurveWeil p` as before.

## lake build (second round)

Done: `lake build` of the default target `IndexK` (which now imports `IndexK.Main` and
`IndexK.Index4.Main`) ended with "Build completed successfully (18415 jobs)". The 31 new modules imported by `Index4/Main` were all compiled by lake (the 32nd file,
`IrrW/Weil.lean`, the alternative proof, is not imported and was compiled separately with `lean`).
No error, no `sorry` warning; every `#print axioms` line lists only `propext`,
`Classical.choice`, `Quot.sound`.
