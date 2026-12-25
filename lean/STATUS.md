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
