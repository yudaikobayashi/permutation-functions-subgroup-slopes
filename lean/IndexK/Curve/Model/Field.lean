/-
The function field of an irreducible plane curve `Φ(t, g) = 0`, `Φ ∈ F[X][Y]`
(inner variable `t`, outer variable `g`): construction, and the data over `F(t)`.

Parts of the proofs follow `abs_affineHypersurfaceCard_sub_card_le_of_pderiv_one` of
`PaperLib/AlgebraicGeometry/LangWeilHypersurface/PlaneCurveBound.lean`
(google-deepmind/formal-papers, Apache-2.0).
-/
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound

open scoped Polynomial Polynomial.Bivariate IntermediateField
open Polynomial

namespace IndexK
namespace Curve

/-- The fraction field of `F[X][Y] / (Φ)` with its two coordinate functions. -/
theorem exists_field {F : Type} [Field F] (Φ : F[X][Y]) (hΦ : Irreducible Φ)
    (hdeg : 1 ≤ Φ.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t g : K),
      Transcendental F t ∧ F⟮t, g⟯ = ⊤ ∧ aevalAeval t g Φ = 0 ∧
        ∀ Θ : F[X][Y], aevalAeval t g Θ = 0 → Φ ∣ Θ := by
  have hprime : (Ideal.span {Φ}).IsPrime :=
    (Ideal.span_singleton_prime hΦ.ne_zero).mpr hΦ.prime
  have _ : IsDomain (F[X][Y] ⧸ Ideal.span {Φ}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hprime
  obtain ⟨π, hπ⟩ : ∃ π : F[X][Y] →ₐ[F] FractionRing (F[X][Y] ⧸ Ideal.span {Φ}),
      ∀ Θ : F[X][Y], π Θ = algebraMap (F[X][Y] ⧸ Ideal.span {Φ})
        (FractionRing (F[X][Y] ⧸ Ideal.span {Φ})) (Ideal.Quotient.mk (Ideal.span {Φ}) Θ) :=
    ⟨(IsScalarTower.toAlgHom F (F[X][Y] ⧸ Ideal.span {Φ})
        (FractionRing (F[X][Y] ⧸ Ideal.span {Φ}))).comp
      (Ideal.Quotient.mkₐ F (Ideal.span {Φ})), fun Θ ↦ by
        simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  have hker : ∀ Θ : F[X][Y], π Θ = 0 ↔ Φ ∣ Θ := fun Θ ↦ by
    rw [hπ, map_eq_zero_iff _ (IsFractionRing.injective (F[X][Y] ⧸ Ideal.span {Φ})
        (FractionRing (F[X][Y] ⧸ Ideal.span {Φ}))),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨t, ht⟩ : ∃ t : FractionRing (F[X][Y] ⧸ Ideal.span {Φ}), t = π (C X) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : FractionRing (F[X][Y] ⧸ Ideal.span {Φ}), g = π Y := ⟨_, rfl⟩
  have haπ : aevalAeval t g = π := by
    subst ht hg
    exact (aevalAevalEquiv F _).apply_symm_apply π
  refine ⟨FractionRing (F[X][Y] ⧸ Ideal.span {Φ}), inferInstance, inferInstance, t, g, ?_, ?_, ?_, ?_⟩
  · intro halg
    obtain ⟨p, hp0, hp⟩ := halg
    have h0 : π (C p) = 0 := by
      rw [← haπ, aevalAeval_C]
      exact hp
    have hdvd := (hker _).mp h0
    have hle := natDegree_le_of_dvd hdvd (C_ne_zero.mpr hp0)
    rw [natDegree_C] at hle
    omega
  · rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := (F[X][Y] ⧸ Ideal.span {Φ})) z
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmemMv : ∀ q : MvPolynomial (Fin 2) F, MvPolynomial.aeval ![t, g] q ∈ F⟮t, g⟯ :=
      fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C]
          exact IntermediateField.algebraMap_mem _ c
        | add p₁ p₂ h₁ h₂ =>
          rw [map_add]
          exact add_mem h₁ h₂
        | mul_X p₁ i hp₁ =>
          rw [map_mul, MvPolynomial.aeval_X]
          refine mul_mem hp₁ ?_
          fin_cases i
          · exact IntermediateField.mem_adjoin_pair_left F t g
          · exact IntermediateField.mem_adjoin_pair_right F t g
    have hmem : ∀ p : F[X][Y], π p ∈ F⟮t, g⟯ := fun p ↦ by
      have h := hmemMv (Bivariate.equivMvPolynomial F p)
      rw [← Bivariate.aevalAeval_comp_equivMvPolynomial_symm, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, haπ] at h
      exact h
    have hdiv := div_mem (hmem pa) (hmem pb)
    rw [hπ, hπ] at hdiv
    convert hdiv
  · exact (congrFun (congrArg DFunLike.coe haπ) Φ).trans ((hker Φ).mpr dvd_rfl)
  · intro Θ hΘ
    rw [haπ] at hΘ
    exact (hker Θ).mp hΘ

section Rat
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem aeval_mv_eq_zero {t g : K} {Φ : F[X][Y]} (hrel : aevalAeval t g Φ = 0) :
    MvPolynomial.aeval ![t, g] (Bivariate.equivMvPolynomial F Φ) = 0 := by
  rw [← Bivariate.aevalAeval_comp_equivMvPolynomial_symm, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  exact hrel

theorem isFunctionField_of_rel {t g : K} (ht : Transcendental F t) (hgen : F⟮t, g⟯ = ⊤)
    {Φ : F[X][Y]} (hΦ0 : Φ ≠ 0) (hrel : aevalAeval t g Φ = 0) : TauCeti.IsFunctionField F K :=
  TauCeti.isFunctionField_of_aeval_eq_zero
    ((map_ne_zero_iff _ (AlgEquiv.injective _)).mpr hΦ0) ht hgen (aeval_mv_eq_zero hrel)

/-- The data over `F(t)`: `g` generates, its minimal polynomial is `Φ / lc`, and
`[K : F(t)] = deg_Y Φ`. -/
theorem ratFunc_data {t g : K} (ht : Transcendental F t) (hgen : F⟮t, g⟯ = ⊤)
    {Φ : F[X][Y]} (hΦ : Irreducible Φ) (hdeg : 1 ≤ Φ.natDegree)
    (hrel : aevalAeval t g Φ = 0) :
    letI := TauCeti.ratFuncAlgebraOfTranscendental ht
    FiniteDimensional (RatFunc F) K ∧ (RatFunc F)⟮g⟯ = ⊤ ∧
    minpoly (RatFunc F) g =
      C (algebraMap F[X] (RatFunc F) Φ.leadingCoeff)⁻¹ * Φ.map (algebraMap F[X] (RatFunc F)) ∧
    Module.finrank F⟮t⟯ K = Φ.natDegree := by
  let _ : Algebra (RatFunc F) K := TauCeti.ratFuncAlgebraOfTranscendental ht
  have _ : IsScalarTower F (RatFunc F) K :=
    TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental ht
  have hx_X : algebraMap (RatFunc F) K RatFunc.X = t :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X ht
  have heval := aeval_mv_eq_zero hrel
  have hK := isFunctionField_of_rel ht hgen hΦ.ne_zero hrel
  have _ : FiniteDimensional F⟮t⟯ K := hK.finiteDimensional_adjoin ht
  have hfd : FiniteDimensional (RatFunc F) K :=
    TauCeti.finiteDimensional_ratFuncAlgebraOfTranscendental ht
  have hy_gen : (RatFunc F)⟮g⟯ = ⊤ := by
    rw [eq_top_iff]
    have hle : F⟮t, g⟯ ≤ ((RatFunc F)⟮g⟯).restrictScalars F := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z (rfl | rfl)
      · rw [← hx_X]; exact IntermediateField.algebraMap_mem _ RatFunc.X
      · exact IntermediateField.mem_adjoin_simple_self _ z
    intro z _
    exact hle (hgen ▸ IntermediateField.mem_top)
  have hφ_prim : Φ.IsPrimitive := hΦ.isPrimitive (by omega)
  have hφ_rat_irr : Irreducible (Φ.map (algebraMap F[X] (RatFunc F))) :=
    (hφ_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).mp hΦ
  have hlc_ne : Φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hΦ.ne_zero
  have hlc_rat_ne : algebraMap F[X] (RatFunc F) Φ.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hlc_ne
  have hφ_rat_lc : (Φ.map (algebraMap F[X] (RatFunc F))).leadingCoeff =
      algebraMap F[X] (RatFunc F) Φ.leadingCoeff :=
    leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc_rat_ne
  have hφ_rat_monic :
      (C (algebraMap F[X] (RatFunc F) Φ.leadingCoeff)⁻¹ *
        Φ.map (algebraMap F[X] (RatFunc F))).Monic := by
    rw [mul_comm, ← hφ_rat_lc]
    exact monic_mul_leadingCoeff_inv hφ_rat_irr.ne_zero
  have hφ_rat_ev : aeval g (Φ.map (algebraMap F[X] (RatFunc F))) = 0 := by
    rw [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
      hx_X, heval]
  have hmin_eq : minpoly (RatFunc F) g =
      C (algebraMap F[X] (RatFunc F) Φ.leadingCoeff)⁻¹ *
        Φ.map (algebraMap F[X] (RatFunc F)) := by
    have hscaled_irr : Irreducible (C (algebraMap F[X] (RatFunc F) Φ.leadingCoeff)⁻¹ *
        Φ.map (algebraMap F[X] (RatFunc F))) :=
      Associated.irreducible
        ⟨(isUnit_C.mpr (inv_ne_zero hlc_rat_ne).isUnit).unit, mul_comm _ _⟩ hφ_rat_irr
    exact (minpoly.eq_of_irreducible_of_monic hscaled_irr (by simp [hφ_rat_ev]) hφ_rat_monic).symm
  have hfinrank_K : Module.finrank (RatFunc F) K = Φ.natDegree := by
    rw [← IntermediateField.finrank_top', ← hy_gen,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral g), hmin_eq]
    have hdeg_mul : (C (algebraMap F[X] (RatFunc F) Φ.leadingCoeff)⁻¹ *
        Φ.map (algebraMap F[X] (RatFunc F))).natDegree =
        (Φ.map (algebraMap F[X] (RatFunc F))).natDegree :=
      natDegree_C_mul (inv_ne_zero hlc_rat_ne)
    rw [hdeg_mul, natDegree_map_eq_of_injective (IsFractionRing.injective F[X] _)]
  refine ⟨hfd, hy_gen, hmin_eq, ?_⟩
  rw [← hx_X, TauCeti.finrank_adjoin_algebraMap_X]
  exact hfinrank_K

end Rat

end Curve
end IndexK

#print axioms IndexK.Curve.exists_field
#print axioms IndexK.Curve.ratFunc_data
