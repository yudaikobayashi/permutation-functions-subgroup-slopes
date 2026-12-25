/-
The function field model of an absolutely irreducible curve `Ψ(x, y) = 0` in the conventions
of `IndexK/Defs.lean` (outer variable `y`, inner variable `x`): `IndexK.Curve.exists_model`.

It is `exists_model_gen` applied to `swap Ψ`: for the good points of `IndexK.GoodPt` the base
is `F(y)` and the generator is `x`.
-/
import IndexK.Curve.Model.Gen
import IndexK.LemmaX.Part1

open scoped Polynomial Polynomial.Bivariate IntermediateField
open Polynomial

namespace IndexK
namespace Curve

theorem goodPt_swap {F : Type} [Field F] {Ψ : F[X][Y]} {P : F × F} (hP : GoodPt Ψ P)
    (hα : 1 ≤ degX Ψ) :
    (Bivariate.swap Ψ).leadingCoeff.eval P.2 ≠ 0 ∧
    ((Bivariate.swap Ψ).map (evalRingHom P.2)).Separable ∧
    ((Bivariate.swap Ψ).map (evalRingHom P.2)).eval P.1 = 0 := by
  obtain ⟨h0, hdeg, hsep⟩ := hP
  rw [LX.eval_C_eq_map_swap] at hdeg hsep
  refine ⟨?_, hsep, ?_⟩
  · intro hlc
    have hdeg' : ((Bivariate.swap Ψ).map (evalRingHom P.2)).natDegree =
        (Bivariate.swap Ψ).natDegree := hdeg
    have hc : ((Bivariate.swap Ψ).map (evalRingHom P.2)).coeff (Bivariate.swap Ψ).natDegree = 0 := by
      rw [coeff_map]
      exact hlc
    have hl : ((Bivariate.swap Ψ).map (evalRingHom P.2)).leadingCoeff = 0 := by
      rw [leadingCoeff, hdeg']
      exact hc
    rw [leadingCoeff_eq_zero.mp hl, natDegree_zero] at hdeg'
    have hα' : 1 ≤ (Bivariate.swap Ψ).natDegree := hα
    omega
  · rw [← LX.eval_C_eq_map_swap]
    exact h0

/-- Translation of the generic statements for `swap Ψ` (base `y`, generator `x`) into the
conventions of `IndexK.GoodPt`. -/
theorem model_swap_aux {F K : Type} [Field F] [Field K] [Algebra F K] {x y : K} {Ψ : F[X][Y]}
    (hα : 1 ≤ degX Ψ)
    (hA : ∀ a b : F, (Bivariate.swap Ψ).leadingCoeff.eval a ≠ 0 →
        ((Bivariate.swap Ψ).map (evalRingHom a)).Separable →
        ((Bivariate.swap Ψ).map (evalRingHom a)).eval b = 0 →
        ∃! Q : TauCeti.Place F K, Q.degree = 1 ∧
          Q.valuation (y - algebraMap F K a) < 1 ∧ Q.valuation (x - algebraMap F K b) < 1)
    (hB : ∀ a b c : F, (Bivariate.swap Ψ).leadingCoeff.eval a ≠ 0 →
        ((Bivariate.swap Ψ).map (evalRingHom a)).Separable →
        2 ≤ (Bivariate.swap Ψ).natDegree →
        (c = b ∨ ¬ ((Bivariate.swap Ψ).natDegree = 2 ∧
          ((Bivariate.swap Ψ).map (evalRingHom a)).eval c = 0)) →
        ∃ R : TauCeti.Place F K, R.ord (y - algebraMap F K a) = 1 ∧
          R.valuation (x - algebraMap F K b) = 1 ∧ R.valuation (x - algebraMap F K c) = 1) :
    (∀ P, GoodPt Ψ P → ∃! Q : TauCeti.Place F K, Q.degree = 1 ∧
          Q.valuation (x - algebraMap F K P.1) < 1 ∧ Q.valuation (y - algebraMap F K P.2) < 1) ∧
      (∀ P, GoodPt Ψ P → 2 ≤ degX Ψ → ∀ c : F,
          (c = P.1 ∨ ¬ (degX Ψ = 2 ∧ Ψ.evalEval c P.2 = 0)) →
          ∃ R : TauCeti.Place F K, R.ord (y - algebraMap F K P.2) = 1 ∧
            R.valuation (x - algebraMap F K P.1) = 1 ∧
            R.valuation (x - algebraMap F K c) = 1) := by
  refine ⟨?_, ?_⟩
  · intro P hP
    obtain ⟨hlc, hsep, hroot⟩ := goodPt_swap hP hα
    obtain ⟨Q, ⟨h1, h2, h3⟩, hu⟩ := hA P.2 P.1 hlc hsep hroot
    exact ⟨Q, ⟨h1, h3, h2⟩, fun Q' hQ' ↦ hu Q' ⟨hQ'.1, hQ'.2.2, hQ'.2.1⟩⟩
  · intro P hP h2 c hc
    obtain ⟨hlc, hsep, hroot⟩ := goodPt_swap hP hα
    refine hB P.2 P.1 c hlc hsep h2 ?_
    rcases hc with hc | hc
    · exact Or.inl hc
    · refine Or.inr fun h ↦ hc ⟨h.1, ?_⟩
      have h' := h.2
      rw [← LX.eval_C_eq_map_swap] at h'
      exact h'

/-- **The function field of the curve `Ψ = 0`.**  `x`, `y` are the coordinate functions. -/
theorem exists_model {F : Type} [Field F] (Ψ : F[X][Y]) (hΨ : AbsIrred Ψ)
    (hα : 1 ≤ degX Ψ) (hβ : 1 ≤ Ψ.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y : K),
      TauCeti.IsFunctionField F K ∧ IsIntegrallyClosedIn F K ∧
      Transcendental F x ∧ Transcendental F y ∧
      Module.finrank F⟮x⟯ K = Ψ.natDegree ∧ Module.finrank F⟮y⟯ K = degX Ψ ∧
      TauCeti.genus F K ≤ (degX Ψ - 1) * (Ψ.natDegree - 1) ∧
      (∀ P, GoodPt Ψ P → ∃! Q : TauCeti.Place F K, Q.degree = 1 ∧
          Q.valuation (x - algebraMap F K P.1) < 1 ∧ Q.valuation (y - algebraMap F K P.2) < 1) ∧
      (∀ P, GoodPt Ψ P → 2 ≤ degX Ψ → ∀ c : F,
          (c = P.1 ∨ ¬ (degX Ψ = 2 ∧ Ψ.evalEval c P.2 = 0)) →
          ∃ R : TauCeti.Place F K, R.ord (y - algebraMap F K P.2) = 1 ∧
            R.valuation (x - algebraMap F K P.1) = 1 ∧
            R.valuation (x - algebraMap F K c) = 1) := by
  have hsw : (Bivariate.swap (Bivariate.swap Ψ)).natDegree = Ψ.natDegree := by
    rw [Bivariate.swap_swap_apply]
  obtain ⟨K, instK, instA, t, g, hK, hex, ht, hg, hf1, hf2, hgenus, hA, hB⟩ :=
    exists_model_gen (Bivariate.swap Ψ) (LX.absIrred_swap hΨ) hα (by rw [hsw]; exact hβ)
  rw [hsw] at hf2 hgenus
  have haux := model_swap_aux (x := g) (y := t) hα hA hB
  exact ⟨K, instK, instA, g, t, hK, hex, hg, ht, hf2, hf1, hgenus, haux.1, haux.2⟩

/-- The form over a prime field. -/
theorem exists_model_zmod {p : ℕ} [Fact p.Prime] (Ψ : (ZMod p)[X][Y]) (hΨ : AbsIrred Ψ)
    (hα : 1 ≤ degX Ψ) (hβ : 1 ≤ Ψ.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K) (x y : K),
      TauCeti.IsFunctionField (ZMod p) K ∧ IsIntegrallyClosedIn (ZMod p) K ∧
      Transcendental (ZMod p) x ∧ Transcendental (ZMod p) y ∧
      Module.finrank (ZMod p)⟮x⟯ K = Ψ.natDegree ∧ Module.finrank (ZMod p)⟮y⟯ K = degX Ψ ∧
      TauCeti.genus (ZMod p) K ≤ (degX Ψ - 1) * (Ψ.natDegree - 1) ∧
      (∀ P, GoodPt Ψ P → ∃! Q : TauCeti.Place (ZMod p) K, Q.degree = 1 ∧
          Q.valuation (x - algebraMap _ K P.1) < 1 ∧ Q.valuation (y - algebraMap _ K P.2) < 1) ∧
      (∀ P, GoodPt Ψ P → 2 ≤ degX Ψ → ∀ c : ZMod p,
          (c = P.1 ∨ ¬ (degX Ψ = 2 ∧ Ψ.evalEval c P.2 = 0)) →
          ∃ R : TauCeti.Place (ZMod p) K, R.ord (y - algebraMap _ K P.2) = 1 ∧
            R.valuation (x - algebraMap _ K P.1) = 1 ∧
            R.valuation (x - algebraMap _ K c) = 1) :=
  exists_model Ψ hΨ hα hβ

end Curve
end IndexK

#print axioms IndexK.Curve.exists_model
#print axioms IndexK.Curve.exists_model_zmod
