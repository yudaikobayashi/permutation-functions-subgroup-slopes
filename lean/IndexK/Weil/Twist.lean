/-
Twist averaging: a bound for the point counts of all twists `y^M = b g(x)`, `b ≠ 0`, gives the
same bound for the character sum `∑_x ψ(g(x))`, `ψ` a multiplicative character of order `M > 1`.
-/
import IndexK.Weil.Defs

open Polynomial Finset

namespace IndexK
namespace Weil

noncomputable section

variable {K : Type*} [Field K] [Fintype K]

/-- A finite field with `M ∣ q - 1` contains a primitive `M`-th root of unity. -/
lemma exists_primitiveRoot_of_dvd {M : ℕ} (hM : M ∣ Fintype.card K - 1) :
    ∃ ζ : K, IsPrimitiveRoot ζ M := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have hq : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (g := g), Nat.card_eq_fintype_card,
      Fintype.card_units]
    intro x
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hg x)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using hk⟩
  have hk0 : (Fintype.card K - 1) / M ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hq hM) (Nat.pos_of_dvd_of_pos hM hq)).ne'
  have h1 : orderOf (g ^ ((Fintype.card K - 1) / M)) = M := by
    rw [orderOf_pow_of_dvd hk0 (by rw [hord]; exact Nat.div_dvd_of_dvd hM), hord,
      Nat.div_div_self hM hq.ne']
  refine ⟨((g ^ ((Fintype.card K - 1) / M) : Kˣ) : K), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have := IsPrimitiveRoot.orderOf (g ^ ((Fintype.card K - 1) / M))
  rwa [h1] at this

/-- The number of `M`-th roots of `u` is `∑_{j < M} ψ(u)^j`, `M` the order of `ψ`
(also for `u = 0`, with `0^0 = 1`). -/
lemma card_roots_eq_sum [DecidableEq K] (ψ : MulChar K ℂ) (u : K) :
    ((univ.filter (fun y : K => y ^ orderOf ψ = u)).card : ℂ)
      = ∑ j ∈ range (orderOf ψ), ψ u ^ j := by
  have hM0 : 0 < orderOf ψ := ψ.orderOf_pos
  have hMdvd : orderOf ψ ∣ Fintype.card K - 1 := ψ.orderOf_dvd_card_sub_one
  have hψM : ψ ^ orderOf ψ = 1 := pow_orderOf_eq_one ψ
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : (univ.filter (fun y : K => y ^ orderOf ψ = 0)) = {0} := by
      ext y; simp [hM0.ne']
    rw [h0, MulChar.map_zero, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.mpr hM0) h
  · obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_of_dvd hMdvd
    have hc := hζ.card_nthRoots u
    have hcard : (univ.filter (fun y : K => y ^ orderOf ψ = u)).card
        = Multiset.card (nthRoots (orderOf ψ) u) := by
      have h1 : univ.filter (fun y : K => y ^ orderOf ψ = u) = (nthRoots (orderOf ψ) u).toFinset := by
        ext y; simp [mem_nthRoots hM0]
      rw [h1, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hu)]
    rw [hcard, hc]
    have hpow : ψ u ^ orderOf ψ = 1 := by
      rw [← MulChar.pow_apply' ψ hM0.ne', hψM, MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)]
    by_cases h : ∃ α : K, α ^ orderOf ψ = u
    · rw [if_pos h]
      obtain ⟨y, rfl⟩ := h
      have hy : y ≠ 0 := by
        rintro rfl
        exact hu (zero_pow hM0.ne')
      have hy1 : ψ (y ^ orderOf ψ) = 1 := by
        rw [map_pow, ← MulChar.pow_apply' ψ hM0.ne', hψM,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]
      simp [hy1]
    · rw [if_neg h]
      have hne : ψ u ≠ 1 := by
        intro h1
        apply h
        obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
        obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hg (Units.mk0 u hu))
        have hiu : ((g : K)) ^ i = u := by
          have := congrArg (fun z : Kˣ => (z : K)) hi
          simpa using this
        have hord : orderOf ψ ∣ i := by
          apply orderOf_dvd_of_pow_eq_one
          rw [MulChar.eq_one_iff]
          intro a
          obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (hg a)
          rw [MulChar.pow_apply_coe, Units.val_pow_eq_pow_val, map_pow, ← pow_mul, mul_comm,
            pow_mul, ← map_pow, hiu, h1, one_pow]
        obtain ⟨k, rfl⟩ := hord
        exact ⟨(g : K) ^ k, by rw [← pow_mul, mul_comm, hiu]⟩
      have h2 := mul_geom_sum (ψ u) (orderOf ψ)
      rw [hpow, sub_self] at h2
      rw [Nat.cast_zero]
      exact ((mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)).symm

/-- The point count as a double sum. -/
lemma kummerCount_eq_sum [DecidableEq K] (m : ℕ) (g : K[X]) :
    kummerCount K m g = ∑ x : K, (univ.filter (fun y : K => y ^ m = g.eval x)).card := by
  unfold kummerCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- Orthogonality: `∑_b ψ⁻¹(b) ψ(b)^j` for `0 ≤ j < ord ψ`. -/
lemma sum_inv_mul_pow (ψ : MulChar K ℂ) (hψ : 1 < orderOf ψ) {j : ℕ} (hj : j < orderOf ψ) :
    ∑ b : K, ψ⁻¹ b * ψ b ^ j = if j = 1 then ((Fintype.card K : ℂ) - 1) else 0 := by
  classical
  have hψ1 : ψ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hψ; exact lt_irrefl _ hψ
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [pow_zero, mul_one]
    rw [if_neg (by norm_num)]
    exact MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hψ1)
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hterm : ∀ b : K, ψ⁻¹ b * ψ b ^ (k + 1) = (ψ ^ k) b := by
      intro b
      have : ψ⁻¹ * ψ ^ (k + 1) = ψ ^ k := by rw [pow_succ', inv_mul_cancel_left]
      rw [← this, MulChar.mul_apply, MulChar.pow_apply' ψ (Nat.succ_ne_zero k)]
    simp only [hterm]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, MulChar.sum_one_eq_card_units, Fintype.card_units, if_pos rfl,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    · rw [if_neg (by omega)]
      exact MulChar.sum_eq_zero_of_ne_one (pow_ne_one_of_lt_orderOf hk.ne' (by omega))

/-- The averaging identity. -/
lemma sum_twist_eq (ψ : MulChar K ℂ) (hψ : 1 < orderOf ψ) (g : K[X]) :
    ∑ b : K, ψ⁻¹ b * ((kummerCount K (orderOf ψ) (C b * g) : ℂ) - (Fintype.card K : ℂ))
      = ((Fintype.card K : ℂ) - 1) * ∑ x : K, ψ (g.eval x) := by
  classical
  have hψ1 : ψ ≠ 1 := by
    intro h; rw [h, orderOf_one] at hψ; exact lt_irrefl _ hψ
  have hN : ∀ b : K, (kummerCount K (orderOf ψ) (C b * g) : ℂ)
      = ∑ x : K, ∑ j ∈ range (orderOf ψ), ψ b ^ j * ψ (g.eval x) ^ j := by
    intro b
    rw [kummerCount_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (card_roots_eq_sum ψ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, map_mul, mul_pow]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hψ1), zero_mul, sub_zero]
  simp only [hN, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  have : ∀ j ∈ range (orderOf ψ), ∑ b : K, ψ⁻¹ b * (ψ b ^ j * ψ (g.eval x) ^ j)
      = if j = 1 then ((Fintype.card K : ℂ) - 1) * ψ (g.eval x) else 0 := by
    intro j hj
    have h1 : ∑ b : K, ψ⁻¹ b * (ψ b ^ j * ψ (g.eval x) ^ j)
        = (∑ b : K, ψ⁻¹ b * ψ b ^ j) * ψ (g.eval x) ^ j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1, sum_inv_mul_pow ψ hψ (Finset.mem_range.mp hj)]
    split_ifs with h
    · rw [h, pow_one]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (range (orderOf ψ)) 1,
    if_pos (Finset.mem_range.mpr hψ)]

/-- **Twist averaging.** If all twists `y^M = b g(x)`, `b ≠ 0`, have `|N_b - q| ≤ B`, then
`‖∑_x ψ(g(x))‖ ≤ B` for every multiplicative character `ψ` of order `M > 1`. -/
theorem twist_bound (ψ : MulChar K ℂ) (hψ : 1 < orderOf ψ) (g : K[X]) (B : ℝ)
    (h : ∀ b : K, b ≠ 0 →
      |(kummerCount K (orderOf ψ) (C b * g) : ℝ) - (Fintype.card K : ℝ)| ≤ B) :
    ‖∑ x : K, ψ (g.eval x)‖ ≤ B := by
  classical
  have hq : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
    linarith
  have hid := sum_twist_eq ψ hψ g
  have hle : ‖∑ b : K, ψ⁻¹ b *
      ((kummerCount K (orderOf ψ) (C b * g) : ℂ) - (Fintype.card K : ℂ))‖
      ≤ ((Fintype.card K : ℝ) - 1) * B := by
    rw [← Finset.sum_erase (a := (0 : K)) univ (by rw [MulChar.map_zero, zero_mul])]
    refine (norm_sum_le _ _).trans ?_
    have hcard : ((univ.erase (0 : K)).card : ℝ) = (Fintype.card K : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [← hcard, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun b hb => ?_
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    have h1 : ‖ψ⁻¹ b‖ = 1 := by
      have hu : IsUnit b := isUnit_iff_ne_zero.mpr hb0
      have hpow : (ψ⁻¹ b) ^ orderOf ψ = 1 := by
        rw [← MulChar.pow_apply' _ (by omega), inv_pow, pow_orderOf_eq_one, inv_one,
          MulChar.one_apply hu]
      exact Complex.norm_eq_one_of_pow_eq_one hpow (by omega)
    have h2 : ((kummerCount K (orderOf ψ) (C b * g) : ℂ) - (Fintype.card K : ℂ))
        = (((kummerCount K (orderOf ψ) (C b * g) : ℝ) - (Fintype.card K : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, h1, one_mul, h2, Complex.norm_real, Real.norm_eq_abs]
    exact h b hb0
  rw [hid, norm_mul] at hle
  have h3 : ‖((Fintype.card K : ℂ) - 1)‖ = (Fintype.card K : ℝ) - 1 := by
    have : ((Fintype.card K : ℂ) - 1) = (((Fintype.card K : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  rw [h3] at hle
  exact le_of_mul_le_mul_left hle hq

end

end Weil
end IndexK
