/-
The power sums `T_n` of the L-function: they are the character sums over the extensions of
degree `n`, and they satisfy the recursion `n A_n = ∑_{k=1}^n T_k A_{n-k}`.
-/
import IndexK.Weil.LFun.Theta

open Polynomial IntermediateField
open scoped Classical

namespace IndexK
namespace Weil

noncomputable section

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F]

lemma splits_of_natDegree_dvd (K : Type*) [Field K] [Fintype K] [Algebra F K] {P : F[X]}
    (hPi : Irreducible P) (hd : P.natDegree ∣ Module.finrank F K) :
    (P.map (algebraMap F K)).Splits := by
  have h1 : P ∣ X ^ Nat.card F ^ Module.finrank F K - X :=
    hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 hd
  have hq : Nat.card F ^ Module.finrank F K = Fintype.card K := by
    rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank]
  rw [hq] at h1
  have h2 : P.map (algebraMap F K) ∣ (X ^ Fintype.card K - X : K[X]) := by
    have := Polynomial.map_dvd (algebraMap F K) h1
    simpa using this
  have hlt : 1 < Fintype.card K := Fintype.one_lt_card
  have hdeg : (X ^ Fintype.card K - X : K[X]).natDegree = Fintype.card K := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; exact hlt),
      natDegree_X_pow]
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have hs : (X ^ Fintype.card K - X : K[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, hdeg]
    exact Finset.card_univ
  exact hs.of_dvd hne h2

lemma card_minpoly_eq (K : Type*) [Field K] [Fintype K] [Algebra F K] {P : F[X]}
    (hPm : P.Monic) (hPi : Irreducible P) :
    (Finset.univ.filter (fun x : K => minpoly F x = P)).card =
      if P.natDegree ∣ Module.finrank F K then P.natDegree else 0 := by
  split_ifs with hd
  · have hcard := card_rootSet_eq_natDegree (K := K) (PerfectField.separable_of_irreducible hPi)
      (splits_of_natDegree_dvd K hPi hd)
    rw [← hcard]
    refine (Fintype.card_of_subtype _ (fun x => ?_)).symm
    rw [Finset.mem_filter, mem_rootSet]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hPi.ne_zero, by rw [← h]; exact minpoly.aeval F x⟩
    · rintro ⟨-, h⟩
      exact ⟨Finset.mem_univ _, (minpoly.eq_of_irreducible_of_monic hPi h hPm).symm⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h
    exact hd (h ▸ minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x))

/-- The power sums: `T_n = ∑ deg P · λ(P)^j` over the pairs `(P, j)` with `j · deg P = n`. -/
def Tco (χ : MulChar F ℂ) (f : F[X]) (a : F) (n : ℕ) : ℂ :=
  ∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
    if j * P.natDegree = n then (P.natDegree : ℂ) * lam χ f a P ^ j else 0

variable (χ : MulChar F ℂ) (f : F[X]) (a : F)

lemma Tco_zero : Tco χ f a 0 = 0 := by simp [Tco]

/-- The character sum over an extension `K` is `T_n`, `n = [K : F]`. -/
lemma extSum_eq_Tco {f : F[X]} (hf : f.Monic) (K : Type*) [Field K] [Fintype K] [Algebra F K] :
    ∑ x : K, χ (a ^ Module.finrank F K * Algebra.norm F (aeval x f)) =
      Tco χ f a (Module.finrank F K) := by
  have hn1 : 1 ≤ Module.finrank F K := Module.finrank_pos
  simp_rw [chi_norm_eq χ hf a K]
  have hmaps : ∀ x ∈ (Finset.univ : Finset K), minpoly F x ∈ irrs F (Module.finrank F K) := by
    intro x _
    have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    rw [mem_irrs]
    exact ⟨minpoly.monic hx, Nat.le_of_dvd hn1 (minpoly.degree_dvd hx), minpoly.irreducible hx⟩
  refine Eq.trans (Finset.sum_fiberwise_of_maps_to' hmaps
    (fun P => lam χ f a P ^ (Module.finrank F K / P.natDegree))).symm ?_
  unfold Tco
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [mem_irrs] at hP
  obtain ⟨hPm, -, hPi⟩ := hP
  rw [Finset.sum_const, card_minpoly_eq K hPm hPi]
  have hk : 0 < P.natDegree := hPi.natDegree_pos
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h, mul_zero] at he; omega
      · exact h
    have hen : e ≤ Module.finrank F K := by rw [he]; exact Nat.le_mul_of_pos_left _ hk
    rw [Finset.sum_eq_single e]
    · rw [if_pos (by rw [he, mul_comm]), he, Nat.mul_div_cancel_left _ hk, nsmul_eq_mul]
    · intro j _ hj
      rw [if_neg]
      intro h
      apply hj
      rw [he, mul_comm] at h
      exact Nat.eq_of_mul_eq_mul_left hk h
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨he1, hen⟩) h
  · rw [zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h
    exact hd ⟨j, by rw [← h, mul_comm]⟩

lemma Tco_eq_big {k n : ℕ} (hkn : k ≤ n) :
    Tco χ f a k = ∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
      if j * P.natDegree = k then (P.natDegree : ℂ) * lam χ f a P ^ j else 0 := by
  unfold Tco
  have hsub : irrs F k ⊆ irrs F n := fun P hP => by
    rw [mem_irrs] at hP ⊢; exact ⟨hP.1, by omega, hP.2.2⟩
  refine Eq.trans (Finset.sum_congr rfl fun P hP =>
    Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hkn) ?_) (Finset.sum_subset hsub ?_)
  · intro j hj hj'
    have hk : 0 < P.natDegree := (mem_irrs.1 hP).2.2.natDegree_pos
    rw [Finset.mem_Icc] at hj hj'
    rw [if_neg]
    intro h
    have : j ≤ j * P.natDegree := Nat.le_mul_of_pos_right _ hk
    omega
  · intro P hP hP'
    rw [mem_irrs] at hP hP'
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [if_neg]
    intro h
    have hdeg : k < P.natDegree := by
      by_contra hc
      exact hP' ⟨hP.1, by omega, hP.2.2⟩
    have : P.natDegree ≤ j * P.natDegree := Nat.le_mul_of_pos_left _ hj.1
    omega

/-- The recursion `n A_n = ∑_{k=1}^n T_k A_{n-k}` (logarithmic derivative of the Euler
product). -/
lemma recursion (n : ℕ) :
    (n : ℂ) * Aco χ f a n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Tco χ f a ij.1 * Aco χ f a ij.2 := by
  have hL : (n : ℂ) * Aco χ f a n = ∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
      if j * P.natDegree ≤ n then
        (P.natDegree : ℂ) * lam χ f a P ^ j * Aco χ f a (n - j * P.natDegree) else 0 := by
    have h1 : (n : ℂ) * ∑ g ∈ monics F n, lam χ f a g =
        ∑ g ∈ monics F n, ∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
          if P ^ j ∣ g then (P.natDegree : ℂ) * lam χ f a g else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g hg => ?_)
      rw [mem_monics] at hg
      have h0 := natDegree_eq_sum_irrs g hg.1 n hg.2.le
      have h2 : ((n : ℕ) : ℂ) = ((∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
          if P ^ j ∣ g then P.natDegree else 0 : ℕ) : ℂ) := by rw [← h0, hg.2]
      rw [h2]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
    rw [Aco, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun P hP => ?_)
    have hPm : P.Monic := (mem_irrs.1 hP).1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_filter, ← Finset.mul_sum, sum_monics_dvd (P ^ j) (hPm.pow j) n,
      hPm.natDegree_pow]
    split_ifs with h
    · have h3 : ∑ h ∈ monics F (n - j * P.natDegree), lam χ f a (P ^ j * h) =
          lam χ f a P ^ j * Aco χ f a (n - j * P.natDegree) := by
        rw [Aco, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun h hh => lam_pow_mul χ f a hPm (mem_monics.1 hh).1 j)
      rw [h3]; ring
    · rw [mul_zero]
  have hR : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Tco χ f a ij.1 * Aco χ f a ij.2 =
      ∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
        if j * P.natDegree ≤ n then
          (P.natDegree : ℂ) * lam χ f a P ^ j * Aco χ f a (n - j * P.natDegree) else 0 := by
    have h4 : ∀ k ∈ Finset.range n.succ, Tco χ f a k * Aco χ f a (n - k) =
        ∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
          if j * P.natDegree = k then
            (P.natDegree : ℂ) * lam χ f a P ^ j * Aco χ f a (n - j * P.natDegree) else 0 := by
      intro k hk
      rw [Tco_eq_big χ f a (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
    refine Eq.trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Tco χ f a i * Aco χ f a j) n) ?_
    refine Eq.trans (Finset.sum_congr rfl h4) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [hL, hR]

end

end Weil
end IndexK
