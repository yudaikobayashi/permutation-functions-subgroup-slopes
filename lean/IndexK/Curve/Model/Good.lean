/-
The two statements on a good fibre used for the curve model (generic form):
* over a root `b` of the fibre `φ(a, Y)` there is exactly one rational place;
* if the fibre has a factor other than `Y - b` and `Y - c`, there is a place at which
  `X - a` has order one and `y - b`, `y - c` are units.
-/
import IndexK.Curve.Model.Points

open scoped Polynomial IntermediateField

namespace IndexK
namespace Curve

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra (RatFunc F) K]
  [IsScalarTower F (RatFunc F) K] [FiniteDimensional (RatFunc F) K]
  {φ : F[X][X]} {y : K}

theorem good_fibre_unique
    (hy_gen : (RatFunc F)⟮y⟯ = ⊤)
    (hmin_eq : minpoly (RatFunc F) y =
        Polynomial.C (algebraMap F[X] (RatFunc F) φ.leadingCoeff)⁻¹ *
          φ.map (algebraMap F[X] (RatFunc F)))
    {a : F} (hlc_a : φ.leadingCoeff.eval a ≠ 0)
    (hsep : (φ.map (Polynomial.evalRingHom a)).Separable)
    (b : F) (hb : (φ.map (Polynomial.evalRingHom a)).eval b = 0) :
    ∃! Q : TauCeti.Place F K, Q.degree = 1 ∧
      Q.valuation (algebraMap (RatFunc F) K RatFunc.X - algebraMap F K a) < 1 ∧
      Q.valuation (y - algebraMap F K b) < 1 := by
  classical
  obtain ⟨S, Q, hS, hprod, hQ, huniq, -⟩ := fiber hy_gen hmin_eq hlc_a hsep
  -- the factor `X - b`
  have hdvd : Polynomial.X - Polynomial.C b ∣ ∏ q : S, q.val := by
    rw [hprod]
    exact Dvd.dvd.mul_left (Polynomial.dvd_iff_isRoot.mpr hb) _
  obtain ⟨q₀, -, hq₀⟩ := (Polynomial.irreducible_X_sub_C b).prime.exists_mem_finset_dvd hdvd
  have hq₀eq : q₀.val = Polynomial.X - Polynomial.C b :=
    (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C b) (hS q₀).1
      ((Polynomial.irreducible_X_sub_C b).associated_of_dvd (hS q₀).2 hq₀)).symm
  obtain ⟨hres, hram, hrel, hval⟩ := hQ q₀
  have hval' : (Q q₀).valuation (y - algebraMap F K b) < 1 := by
    have h := hval
    rw [hq₀eq] at h
    simpa [Polynomial.aeval_C] using h
  refine ⟨Q q₀, ⟨?_, ?_, hval'⟩, ?_⟩
  · have h := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) (Q q₀)
    rw [hres, hrel, hq₀eq, TauCeti.Place.degree_adicOfIrreducible_X_sub_C,
      Polynomial.natDegree_X_sub_C] at h
    exact h
  · rw [← algebraMap_algebraMap_X_sub_C, TauCeti.Place.valuation_algebraMap_restrict F (RatFunc F),
      hres]
    refine pow_lt_one₀ zero_le ?_ (TauCeti.Place.ramificationIdx_pos (RatFunc F) (Q q₀)).ne'
    exact (TauCeti.Place.valuation_lt_one_iff_ord_pos _ (X_sub_C_ne_zero' a)).mpr
      (by rw [ord_adic_X_sub_C]; exact one_pos)
  · rintro Q' ⟨hdeg, hva, hvb⟩
    refine huniq Q' (restrict_eq_of_valuation_lt_one Q' hdeg a hva) q₀ ?_
    rw [hq₀eq]
    simpa [Polynomial.aeval_C] using hvb

/-- A finite set of monic polynomials whose product has degree `≥ 2` contains a member
other than `X - b` and `X - c`, unless the product has degree `2` and `X - c` is a member
(with `c ≠ b`). -/
theorem exists_other_factor (S : Finset F[X]) (hS : ∀ q ∈ S, q.Monic)
    (h2 : 2 ≤ (∏ q ∈ S, q).natDegree) (b c : F)
    (hc : c = b ∨ ¬ ((∏ q ∈ S, q).natDegree = 2 ∧ Polynomial.X - Polynomial.C c ∈ S)) :
    ∃ q ∈ S, q ≠ Polynomial.X - Polynomial.C b ∧ q ≠ Polynomial.X - Polynomial.C c := by
  classical
  by_contra hno
  have hall : ∀ q ∈ S, q = Polynomial.X - Polynomial.C b ∨
      q = Polynomial.X - Polynomial.C c := by
    intro q hq
    by_contra h
    rw [not_or] at h
    exact hno ⟨q, hq, h.1, h.2⟩
  have hsub : S ⊆ {Polynomial.X - Polynomial.C b, Polynomial.X - Polynomial.C c} := by
    intro q hq
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hall q hq
  have h1 : ∀ q ∈ S, q.natDegree = 1 := by
    intro q hq
    rcases hall q hq with h | h <;> rw [h, Polynomial.natDegree_X_sub_C]
  have hsum : ∑ q ∈ S, q.natDegree = S.card := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (∏ q ∈ S, q).natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic S (fun q ↦ q) hS]
    exact hsum
  have hle := Finset.card_le_card hsub
  rcases hc with rfl | hc
  · rw [Finset.pair_eq_singleton, Finset.card_singleton] at hle
    omega
  · have h2' : ({Polynomial.X - Polynomial.C b, Polynomial.X - Polynomial.C c} :
        Finset F[X]).card ≤ 2 := Finset.card_le_two
    have hSeq : S = {Polynomial.X - Polynomial.C b, Polynomial.X - Polynomial.C c} :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    apply hc
    refine ⟨by omega, ?_⟩
    rw [hSeq]
    simp

theorem good_fibre_other
    (hy_gen : (RatFunc F)⟮y⟯ = ⊤)
    (hmin_eq : minpoly (RatFunc F) y =
        Polynomial.C (algebraMap F[X] (RatFunc F) φ.leadingCoeff)⁻¹ *
          φ.map (algebraMap F[X] (RatFunc F)))
    {a : F} (hlc_a : φ.leadingCoeff.eval a ≠ 0)
    (hsep : (φ.map (Polynomial.evalRingHom a)).Separable)
    (h2 : 2 ≤ φ.natDegree) (b c : F)
    (hc : c = b ∨ ¬ (φ.natDegree = 2 ∧ (φ.map (Polynomial.evalRingHom a)).eval c = 0)) :
    ∃ R : TauCeti.Place F K,
      R.ord (algebraMap (RatFunc F) K RatFunc.X - algebraMap F K a) = 1 ∧
      R.valuation (y - algebraMap F K b) = 1 ∧ R.valuation (y - algebraMap F K c) = 1 := by
  classical
  obtain ⟨S, Q, hS, hprod, hQ, -, -⟩ := fiber hy_gen hmin_eq hlc_a hsep
  have hprod' : ∏ q ∈ S, q = Polynomial.C (φ.leadingCoeff.eval a)⁻¹ *
      φ.map (Polynomial.evalRingHom a) := by
    rw [← hprod]
    exact (Finset.prod_coe_sort S (fun q ↦ q)).symm
  have hdegS : (∏ q ∈ S, q).natDegree = φ.natDegree := by
    rw [hprod', Polynomial.natDegree_C_mul (inv_ne_zero hlc_a)]
    exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc_a
  have hc' : c = b ∨ ¬ ((∏ q ∈ S, q).natDegree = 2 ∧ Polynomial.X - Polynomial.C c ∈ S) := by
    rcases hc with h | h
    · exact Or.inl h
    · refine Or.inr fun h13 ↦ h ⟨by rw [← hdegS]; exact h13.1, ?_⟩
      have hdvd : Polynomial.X - Polynomial.C c ∣ ∏ q ∈ S, q :=
        Finset.dvd_prod_of_mem (fun q ↦ q) h13.2
      rw [hprod'] at hdvd
      have hroot : (Polynomial.C (φ.leadingCoeff.eval a)⁻¹ *
          φ.map (Polynomial.evalRingHom a)).eval c = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.eval_mul, Polynomial.eval_C] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left (inv_ne_zero hlc_a)
  obtain ⟨q, hqS, hqb, hqc⟩ := exists_other_factor S (fun q hq ↦ (hS ⟨q, hq⟩).1)
    (by rw [hdegS]; exact h2) b c hc'
  obtain ⟨q₁, rfl⟩ : ∃ q₁ : S, q₁.val = q := ⟨⟨q, hqS⟩, rfl⟩
  obtain ⟨hres, hram, hrel, hval⟩ := hQ q₁
  have hyint : y ∈ (Q q₁).integers :=
    (Q q₁).mem_integers_of_aeval_mem_integers
      (hS q₁).2.natDegree_pos.ne'
      ((Q q₁).mem_integers_iff.mpr hval.le)
  have hunit : ∀ d : F, q₁.val ≠ Polynomial.X - Polynomial.C d →
      (Q q₁).valuation (y - algebraMap F K d) = 1 := by
    intro d hd
    have hle : (Q q₁).valuation (y - algebraMap F K d) ≤ 1 :=
      (Q q₁).mem_integers_iff.mp (sub_mem hyint ((Q q₁).algebraMap_mem_integers d))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact absurd (eq_X_sub_C_of_valuation_lt_one (Q q₁) (hS q₁).1 (hS q₁).2 hval d hlt) hd
    · exact heq
  refine ⟨Q q₁, ?_, hunit b hqb, hunit c hqc⟩
  rw [← algebraMap_algebraMap_X_sub_C, TauCeti.Place.ord_algebraMap_restrict F (RatFunc F),
    hram, hres, ord_adic_X_sub_C]
  simp

end

end Curve
end IndexK

#print axioms IndexK.Curve.good_fibre_unique
#print axioms IndexK.Curve.good_fibre_other
