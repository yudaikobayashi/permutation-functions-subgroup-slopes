/-
Record of the one external theorem used (PaperLib, on top of TauCeti): its statement, the
definitions occurring in it, and its axioms.  Nothing here is used by other files.
-/
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound

#check @MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible
#print MvPolynomial.IsAbsolutelyIrreducible
#print MvPolynomial.affineHypersurfaceCard
#print axioms MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible

/-- The external theorem restated with Mathlib's notions only: `f ∈ F[X₀, X₁]` over a finite
field `F`, irreducible over the algebraic closure; `N` = number of `x ∈ F²` with `f(x) = 0`;
then `|N - q| ≤ (d-1)(d-2)√q + d³`, `d` the total degree. -/
theorem IndexK.Weil.planeCurveBound_mathlibForm {F : Type*} [Field F] [Fintype F]
    {f : MvPolynomial (Fin 2) F}
    (hf : Irreducible (f.map (algebraMap F (AlgebraicClosure F)))) :
    |(Nat.card {x : Fin 2 → F // MvPolynomial.eval x f = 0} : ℝ) - (Fintype.card F : ℝ)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
        (f.totalDegree : ℝ) ^ 3 := by
  have h := MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible
    (MvPolynomial.isAbsolutelyIrreducible_iff.2 hf)
  rwa [MvPolynomial.affineHypersurfaceCard_eq_natCard] at h

#print axioms IndexK.Weil.planeCurveBound_mathlibForm
