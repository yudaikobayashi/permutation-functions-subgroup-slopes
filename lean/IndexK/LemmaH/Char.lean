/-
Lemma 12 (hyperbolas), part 1: characters of exact order `k`, the indicator identity (eq:ind),
and a general bound for character sums of products of linear factors (from `LemmaW`).
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemH

variable {p : ℕ} [Fact p.Prime]

lemma e_pos {k e : ℕ} (hp : p = k * e + 1) : 0 < e := by
  rcases Nat.eq_zero_or_pos e with h | h
  · rw [h, mul_zero, zero_add] at hp
    have := (Fact.out : p.Prime).two_le
    omega
  · exact h

lemma k_pos {k e : ℕ} (hp : p = k * e + 1) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h, zero_mul, zero_add] at hp
    have := (Fact.out : p.Prime).two_le
    omega
  · exact h

/-- There is a multiplicative character of order exactly `k`. -/
lemma exists_omega {k e : ℕ} (hp : p = k * e + 1) :
    ∃ ω : MulChar (ZMod p) ℂ, orderOf ω = k := by
  have hk : k ≠ 0 := (k_pos hp).ne'
  have hdvd : k ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]
    exact ⟨e, by omega⟩
  exact MulChar.exists_mulChar_orderOf (ZMod p) hdvd (Complex.isPrimitiveRoot_exp k hk)

lemma omega_pow_k {k : ℕ} (hk : 0 < k) (ω : MulChar (ZMod p) ℂ) (hω : orderOf ω = k)
    {x : ZMod p} (hx : x ≠ 0) : ω x ^ k = 1 := by
  rw [← MulChar.pow_apply' ω hk.ne', ← hω, pow_orderOf_eq_one]
  exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)

lemma omega_norm {k : ℕ} (hk : 0 < k) (ω : MulChar (ZMod p) ℂ) (hω : orderOf ω = k)
    {x : ZMod p} (hx : x ≠ 0) : ‖ω x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (omega_pow_k hk ω hω hx) hk.ne'

lemma omega_ne_zero {k : ℕ} (hk : 0 < k) (ω : MulChar (ZMod p) ℂ) (hω : orderOf ω = k)
    {x : ZMod p} (hx : x ≠ 0) : ω x ≠ 0 := by
  intro h
  have := omega_norm hk ω hω hx
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The kernel of a character of exact order `k` is `C = {x : x^e = 1}`. -/
lemma omega_eq_one_iff {k e : ℕ} (hp : p = k * e + 1) (ω : MulChar (ZMod p) ℂ)
    (hω : orderOf ω = k) {x : ZMod p} (hx : x ≠ 0) : ω x = 1 ↔ x ^ e = 1 := by
  have he : 0 < e := e_pos hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = k * e := by
    have h1 : Nat.card (ZMod p)ˣ = Nat.card (ZMod p) - 1 := Nat.card_units (ZMod p)
    rw [h1, Nat.card_eq_fintype_card, ZMod.card]
    omega
  have hord : orderOf g = k * e := by
    rw [orderOf_eq_card_of_forall_mem_powers hg, hcard]
  have hgk : (ω (g : ZMod p)) ^ k = 1 := omega_pow_k (k_pos hp) ω hω g.ne_zero
  have hζ : ∀ t : ℕ, (ω (g : ZMod p)) ^ t = 1 ↔ k ∣ t := by
    intro t
    constructor
    · intro h
      rw [← hω]
      apply orderOf_dvd_of_pow_eq_one
      ext y
      obtain ⟨s, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg y)
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, Units.val_pow_eq_pow_val, map_pow,
        ← pow_mul, mul_comm, pow_mul, h, one_pow]
    · rintro ⟨c, rfl⟩
      rw [pow_mul, hgk, one_pow]
  obtain ⟨t, ht⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 x hx))
  have hxg : x = (g : ZMod p) ^ t := by
    have h1 := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) ht
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at h1
    exact h1.symm
  rw [hxg, map_pow, hζ, ← pow_mul]
  have h2 : ((g : ZMod p) ^ (t * e) = 1) ↔ g ^ (t * e) = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
  rw [h2, ← orderOf_dvd_iff_pow_eq_one, hord]
  exact (Nat.mul_dvd_mul_iff_right he).symm

/-- The indicator identity (eq:ind). -/
lemma ind_sum {k e : ℕ} (hp : p = k * e + 1) (ω : MulChar (ZMod p) ℂ)
    (hω : orderOf ω = k) {x : ZMod p} (hx : x ≠ 0) :
    ∑ i ∈ Finset.range k, ω x ^ i = if x ^ e = 1 then (k : ℂ) else 0 := by
  by_cases h : x ^ e = 1
  · rw [if_pos h, (omega_eq_one_iff hp ω hω hx).mpr h]
    simp
  · rw [if_neg h]
    have h1 : ω x ≠ 1 := fun h' => h ((omega_eq_one_iff hp ω hω hx).mp h')
    have h2 := geom_sum_mul (ω x) k
    rw [omega_pow_k (k_pos hp) ω hω hx, sub_self] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (sub_eq_zero.mp h3) h1

/-- Root multiplicities of a product of powers of linear factors. -/
lemma rootMult_prod {ι : Type*} [Fintype ι] (c : ι → ZMod p) (m : ι → ℕ) (z : ZMod p) :
    (∏ j, (X - C (c j)) ^ m j : (ZMod p)[X]).rootMultiplicity z =
      ∑ j, if c j = z then m j else 0 := by
  have hne : (∏ j, (X - C (c j)) ^ m j : (ZMod p)[X]) ≠ 0 :=
    (monic_prod_of_monic _ _ fun j _ => (monic_X_sub_C (c j)).pow (m j)).ne_zero
  rw [← count_roots, roots_prod _ _ hne, Multiset.count_bind]
  simp only [roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]
  rw [← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : c j = z
  · simp [h]
  · have h' : ¬ z = c j := fun h'' => h h''.symm
    simp [h, h']

/-- Weil's bound (from `LemmaW`) for the character sum of a product of powers of linear
factors `∏_j (t - c_j)^{m_j}`: if at some point `z` the total exponent is not divisible by the
order of the character, the sum over the `t` outside the points `c_j` is at most
`(#points - 1) √p` in absolute value. -/
theorem charsum_bound (hW : LemmaW p) (ω : MulChar (ZMod p) ℂ) (hω : ω ≠ 1)
    {ι : Type*} [Fintype ι] (c : ι → ZMod p) (m : ι → ℕ) (z : ZMod p)
    (hz : ¬ orderOf ω ∣ ∑ j, if c j = z then m j else 0) :
    ‖∑ t ∈ Finset.univ.filter (fun t : ZMod p => ∀ j, t ≠ c j), ∏ j, ω (t - c j) ^ m j‖ ≤
      (((Finset.univ.image c).card : ℝ) - 1) * Real.sqrt p := by
  have hinj : Function.Injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) :=
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  have h1 : ¬ (orderOf ω ∣ ((∏ j, (X - C (c j)) ^ m j : (ZMod p)[X]).map
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).rootMultiplicity
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) z)) := by
    rw [← eq_rootMultiplicity_map hinj z, rootMult_prod]
    exact hz
  have h2 : ∀ w, (((∏ j, (X - C (c j)) ^ m j : (ZMod p)[X]) * 1).map
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).IsRoot w →
        w ∈ (Finset.univ.image c).image (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) := by
    intro w hw
    rw [mul_one, Polynomial.map_prod] at hw
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      IsRoot.def, eval_prod, eval_pow, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff] at hw
    obtain ⟨j, -, hj⟩ := hw
    have hj' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hj)
    rw [hj']
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h := hW ω hω (∏ j, (X - C (c j)) ^ m j) 1 isCoprime_one_right
    ⟨algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) z, Or.inl h1⟩
    ((Finset.univ.image c).image (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) h2
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr 1
    refine Finset.sum_congr ?_ ?_
    · ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h' hmem
        obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp hmem
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
        exact h' j (hinj hat).symm
      · intro h' j hj
        exact h' (Finset.mem_image.mpr ⟨c j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
          by rw [hj]⟩)
    · intro t _
      rw [eval_prod, eval_one, div_one, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [eval_pow, eval_sub, eval_X, eval_C, map_pow]
  · have hc : (((Finset.univ.image c).image
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).card : ℝ) ≤
        ((Finset.univ.image c).card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hs : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
    nlinarith

end LemH
end IndexK
