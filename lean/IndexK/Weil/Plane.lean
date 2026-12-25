/-
`PlaneKummer` (the point count for the curves `y^m = g(x)`) from the plane curve bound of
PaperLib (`google-deepmind/formal-papers`, on top of `TauCeti`), and with it `WeilPoly p`.
-/
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound
import IndexK.Defs
import IndexK.Weil.Weak
import IndexK.Weil.LFun
import IndexK.Weil.Assemble

open Polynomial

namespace IndexK
namespace Weil

theorem totalDegree_kummer_le {K : Type*} [Field K] (m : ℕ) (g : K[X]) :
    (Polynomial.Bivariate.equivMvPolynomial K (kummerPoly m g)).totalDegree ≤ max m g.natDegree := by
  have h1 : Polynomial.Bivariate.equivMvPolynomial K (kummerPoly m g) =
      MvPolynomial.X 1 ^ m - ∑ i ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ i := by
    conv_lhs => rw [kummerPoly, g.as_sum_range_C_mul_X_pow]
    simp [Polynomial.Bivariate.equivMvPolynomial_C_C, Polynomial.Bivariate.equivMvPolynomial_C_X,
      Polynomial.Bivariate.equivMvPolynomial_X, map_sum]
  rw [h1]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le_max ?_ ?_)
  · exact (MvPolynomial.totalDegree_X_pow (1 : Fin 2) m).le
  · refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
    have := Finset.mem_range.1 hi
    omega

theorem planeKummer : PlaneKummer := by
  intro K _ _ m g _ hirr
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Fin 2) K,
      φ = Polynomial.Bivariate.equivMvPolynomial K (kummerPoly m g) := ⟨_, rfl⟩
  have habs : φ.IsAbsolutelyIrreducible := by
    rw [MvPolynomial.isAbsolutelyIrreducible_iff]
    have h : φ.map (algebraMap K (AlgebraicClosure K)) =
        Polynomial.Bivariate.equivMvPolynomial (AlgebraicClosure K)
          ((kummerPoly m g).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
      apply (Polynomial.Bivariate.equivMvPolynomial (AlgebraicClosure K)).symm.injective
      rw [Polynomial.Bivariate.equivMvPolynomial_symm_map, AlgEquiv.symm_apply_apply, hφ,
        AlgEquiv.symm_apply_apply]
    rw [h]
    exact (MulEquiv.irreducible_iff
      (Polynomial.Bivariate.equivMvPolynomial (AlgebraicClosure K)).toMulEquiv).2 hirr
  have hmain := MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible habs
  have hcard : MvPolynomial.affineHypersurfaceCard K φ = kummerCount K m g := by
    rw [MvPolynomial.affineHypersurfaceCard_eq_natCard, kummerCount]
    refine Nat.card_congr ((finTwoArrowEquiv K).subtypeEquiv ?_)
    intro v
    rw [hφ, Polynomial.Bivariate.eval_equivMvPolynomial]
    simp [kummerPoly, Polynomial.evalEval, sub_eq_zero]
  have hD1 : 1 ≤ φ.totalDegree := habs.totalDegree_pos
  have hD2 : φ.totalDegree ≤ max m g.natDegree := hφ ▸ totalDegree_kummer_le m g
  have hpb : planeBound φ.totalDegree φ.totalDegree (Fintype.card K) ≤
      planeBound m g.natDegree (Fintype.card K) :=
    planeBound_mono (by simpa using hD1) (by simpa using hD2)
  rw [hcard] at hmain
  refine le_trans ?_ hpb
  simpa [planeBound] using hmain

/-- Weil's bound for multiplicative character sums with polynomial argument
(Lidl–Niederreiter, Theorem 5.41, prime field): the hypothesis `WeilPoly p` of the paper's
formalization, without hypotheses. -/
theorem weilPoly (p : ℕ) [Fact p.Prime] : WeilPoly p :=
  weilPoly_of p (weakBound p planeKummer) (lRoots p)

end Weil
end IndexK

#print axioms IndexK.Weil.planeKummer
#print axioms IndexK.Weil.weilPoly
