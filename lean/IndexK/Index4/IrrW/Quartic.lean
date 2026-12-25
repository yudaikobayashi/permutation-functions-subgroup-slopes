/-
Lemma 23 of the paper (`lem:quartic`): a polynomial of degree at most four over `F_p`, `p ≥ 17`,
all of whose values on `F_p` are squares, is of the form `c G₀²`.  (Stepanov's method in its
simplest instance; no character sum estimate is used.)

The proof follows the paper, in a form without rational functions: with `u = x^p - x` and
`m = (p-1)/2`, the polynomial `2Δ^{m+2} - 2Δ² - uΔΔ'` vanishes to order two on `F_p`, so it is
`u² q` with `deg q ≤ 6` (this `q` is `2ΔQ` for the `Q` of the paper).
-/
import Mathlib

open Polynomial

open scoped Classical

namespace IndexK

namespace IrrW

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-! ### Polynomials with a vanishing Wronskian -/

theorem coeff_X_mul_derivative (A : (ZMod p)[X]) (m : ℕ) :
    (X * derivative A).coeff m = (m : ZMod p) * A.coeff m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem natDegree_X_mul_derivative_le (A : (ZMod p)[X]) :
    (X * derivative A).natDegree ≤ A.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_X_mul_derivative, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

/-- If `A' B = A B'`, `A, B ≠ 0` of degree less than `p`, then `deg A = deg B`. -/
theorem wr_deg (A B : (ZMod p)[X]) (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hA : A.natDegree < p)
    (hB : B.natDegree < p) (h : derivative A * B = A * derivative B) :
    A.natDegree = B.natDegree := by
  have h' : (X * derivative A) * B = A * (X * derivative B) := by linear_combination X * h
  have hc := congrArg (fun f : (ZMod p)[X] => f.coeff (A.natDegree + B.natDegree)) h'
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_X_mul_derivative_le A) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_X_mul_derivative_le B),
    coeff_X_mul_derivative, coeff_X_mul_derivative] at hc
  have ha : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hA0
  have hb : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hmn : ((A.natDegree : ℕ) : ZMod p) = ((B.natDegree : ℕ) : ZMod p) := by
    have h3 : (A.coeff A.natDegree * B.coeff B.natDegree) *
        ((A.natDegree : ZMod p) - (B.natDegree : ZMod p)) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd h4 (mul_ne_zero ha hb)
    · exact sub_eq_zero.mp h4
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hmn
  exact hmn

/-- If `A' B = A B'` with `B ≠ 0` and both of degree less than `p`, then `A = c B`. -/
theorem wronskian_const (A B : (ZMod p)[X]) (hB0 : B ≠ 0) (hA : A.natDegree < p)
    (hB : B.natDegree < p) (h : derivative A * B = A * derivative B) :
    ∃ c : ZMod p, A = C c * B := by
  by_cases hA0 : A = 0
  · exact ⟨0, by simp [hA0]⟩
  have hd := wr_deg A B hA0 hB0 hA hB h
  have hlb : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have hla : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA0
  refine ⟨A.leadingCoeff / B.leadingCoeff, ?_⟩
  by_contra hne
  have hA1 : A - C (A.leadingCoeff / B.leadingCoeff) * B ≠ 0 := sub_ne_zero.mpr hne
  have hc0 : A.leadingCoeff / B.leadingCoeff ≠ 0 := div_ne_zero hla hlb
  have hdeg : A.degree = (C (A.leadingCoeff / B.leadingCoeff) * B).degree := by
    rw [degree_C_mul hc0, degree_eq_natDegree hA0, degree_eq_natDegree hB0, hd]
  have hlc : A.leadingCoeff = (C (A.leadingCoeff / B.leadingCoeff) * B).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlb]
  have hlt := natDegree_lt_natDegree hA1 (degree_sub_lt_left hdeg hA0 hlc)
  have h1 : derivative (A - C (A.leadingCoeff / B.leadingCoeff) * B) * B =
      (A - C (A.leadingCoeff / B.leadingCoeff) * B) * derivative B := by
    rw [derivative_sub, derivative_C_mul]
    linear_combination h
  have := wr_deg _ B hA1 hB0 (hlt.trans hA) hB h1
  omega

/-! ### The polynomial `u = x^p - x` -/

/-- `u = x^p - x`. -/
def uP (p : ℕ) [Fact p.Prime] : (ZMod p)[X] := X ^ p - X

theorem derivative_uP : derivative (uP p) = -1 := by
  rw [uP, derivative_sub, derivative_X_pow, derivative_X, ZMod.natCast_self, C_0, zero_mul,
    zero_sub]

theorem eval_uP (t : ZMod p) : (uP p).eval t = 0 := by
  rw [uP, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self]

theorem natDegree_uP : (uP p).natDegree = p :=
  natDegree_eq_of_degree_eq_some (degree_X_pow_sub_X (Fact.out : p.Prime).one_lt)

theorem uP_ne_zero : uP p ≠ 0 := by
  intro h
  have := natDegree_uP (p := p)
  rw [h, natDegree_zero] at this
  exact (Fact.out : p.Prime).ne_zero this.symm

theorem monic_uP : (uP p).Monic := by
  refine monic_X_pow_sub ?_
  rw [degree_X]
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem prod_eq_uP : ∏ a : ZMod p, (X - C a) = uP p := by
  have hdvd : ∏ a : ZMod p, (X - C a) ∣ uP p :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C Function.injective_id)
      (fun a => dvd_iff_isRoot.mpr (eval_uP a))
  have hm : (∏ a : ZMod p, (X - C a)).Monic := monic_prod_X_sub_C _ _
  have hdeg : (∏ a : ZMod p, (X - C a)).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp [ZMod.card]
  exact (eq_of_monic_of_dvd_of_natDegree_le hm monic_uP hdvd
    (by rw [natDegree_uP, hdeg])).symm

theorem uP_dvd {g : (ZMod p)[X]} (h : ∀ t, g.eval t = 0) : uP p ∣ g := by
  rw [← prod_eq_uP]
  exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C Function.injective_id)
    (fun a => dvd_iff_isRoot.mpr (h a))

/-- A polynomial vanishing to order two at every point of `F_p` is divisible by `u²`. -/
theorem uP_sq_dvd {f : (ZMod p)[X]} (h0 : ∀ t, f.eval t = 0)
    (h1 : ∀ t, (derivative f).eval t = 0) : ∃ q, f = uP p * uP p * q := by
  obtain ⟨g, hg⟩ := uP_dvd h0
  have hg0 : ∀ t, g.eval t = 0 := by
    intro t
    have h := h1 t
    rw [hg, derivative_mul, derivative_uP, eval_add, eval_mul, eval_mul, eval_uP, eval_neg,
      eval_one, zero_mul, add_zero] at h
    linear_combination (-1 : ZMod p) * h
  obtain ⟨q, hq⟩ := uP_dvd hg0
  exact ⟨q, by rw [hg, hq]; ring⟩

/-! ### The differential equations -/

theorem nd_two : (2 : (ZMod p)[X]).natDegree ≤ 0 := by
  rw [← C_ofNat]; exact (natDegree_C _).le

theorem nd_three : (3 : (ZMod p)[X]).natDegree ≤ 0 := by
  rw [← C_ofNat]; exact (natDegree_C _).le

theorem nd_four : (4 : (ZMod p)[X]).natDegree ≤ 0 := by
  rw [← C_ofNat]; exact (natDegree_C _).le

/-- The identities (7.3) of the paper, for the polynomial `q = 2ΔQ`. -/
theorem stepanov (hp : 11 ≤ p) (Δ : (ZMod p)[X]) (hΔ0 : Δ ≠ 0) (hdeg : Δ.natDegree ≤ 4)
    (hsq : ∀ t, IsSquare (Δ.eval t)) :
    ∃ q : (ZMod p)[X], q.natDegree ≤ 6 ∧
      4 * q = 2 * Δ * derivative (derivative Δ) - derivative Δ * derivative Δ ∧
      2 * Δ * derivative q = 3 * derivative Δ * q := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hpm : p / 2 = m := by omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = derivative Δ := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = derivative d1 := ⟨_, rfl⟩
  rw [← hd1, ← hd2]
  have hd1deg : d1.natDegree ≤ 3 := by
    rw [hd1]; exact (natDegree_derivative_le Δ).trans (by omega)
  have hd2deg : d2.natDegree ≤ 2 := by
    rw [hd2]; exact (natDegree_derivative_le d1).trans (by omega)
  obtain ⟨c, hcdef⟩ : ∃ c : ZMod p, c = ((m + 2 : ℕ) : ZMod p) := ⟨_, rfl⟩
  have hc : (2 : ZMod p) * c = 3 := by
    have h0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
      rw [← hm]; exact ZMod.natCast_self p
    rw [hcdef]
    push_cast at h0 ⊢
    linear_combination h0
  have hc' : (2 : (ZMod p)[X]) * C c = 3 := by
    rw [← C_ofNat 2, ← C_mul, hc, C_ofNat]
  have h2d : derivative (2 : (ZMod p)[X]) = 0 := derivative_ofNat 2
  have hK' : derivative (Δ ^ (m + 2)) = C c * Δ ^ (m + 1) * d1 := by
    rw [derivative_pow, show m + 2 - 1 = m + 1 from rfl, hd1, hcdef]
  have hpowm : ∀ t : ZMod p, Δ.eval t ≠ 0 → Δ.eval t ^ m = 1 := by
    intro t ht
    have := (ZMod.euler_criterion p ht).mp (hsq t)
    rwa [hpm] at this
  obtain ⟨f, hf⟩ : ∃ f : (ZMod p)[X],
      f = 2 * Δ ^ (m + 2) - 2 * (Δ * Δ) - uP p * (Δ * d1) := ⟨_, rfl⟩
  have hf' : derivative f = 2 * (C c * Δ ^ (m + 1) * d1) - 2 * (d1 * Δ + Δ * d1) -
      (-1 * (Δ * d1) + uP p * (d1 * d1 + Δ * d2)) := by
    rw [hf]
    simp only [derivative_sub, derivative_mul, h2d, hK', derivative_uP, ← hd1, ← hd2]
    ring
  have h0 : ∀ t, f.eval t = 0 := by
    intro t
    have ha : Δ.eval t ^ (m + 2) = Δ.eval t * Δ.eval t := by
      by_cases h : Δ.eval t = 0
      · rw [h]; simp
      · rw [pow_add, hpowm t h]; ring
    rw [hf]
    simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_uP, zero_mul, sub_zero]
    rw [ha]
    ring
  have h1 : ∀ t, (derivative f).eval t = 0 := by
    intro t
    have ha : Δ.eval t ^ (m + 1) = Δ.eval t := by
      by_cases h : Δ.eval t = 0
      · rw [h]; simp
      · rw [pow_succ, hpowm t h, one_mul]
    rw [hf']
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_C, eval_uP, eval_neg,
      eval_one, zero_mul, add_zero]
    rw [ha]
    linear_combination (Δ.eval t * d1.eval t) * hc
  obtain ⟨q, hq⟩ := uP_sq_dvd h0 h1
  obtain ⟨q', hq'⟩ : ∃ q', q' = derivative q := ⟨_, rfl⟩
  -- the degree of `q`
  have hfdeg : f.natDegree ≤ 2 * p + 6 := by
    rw [hf]
    refine (natDegree_sub_le_of_le (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le nd_two (natDegree_pow_le_of_le (m + 2) hdeg))
      (natDegree_mul_le_of_le nd_two (natDegree_mul_le_of_le hdeg hdeg)))
      (natDegree_mul_le_of_le natDegree_uP.le (natDegree_mul_le_of_le hdeg hd1deg))).trans ?_
    omega
  have hqdeg : q.natDegree ≤ 6 := by
    by_cases hq0 : q = 0
    · rw [hq0, natDegree_zero]; omega
    · have := congrArg natDegree hq
      rw [natDegree_mul (mul_ne_zero uP_ne_zero uP_ne_zero) hq0,
        natDegree_mul uP_ne_zero uP_ne_zero, natDegree_uP] at this
      omega
  -- the differential equation for `2Δ^{m+2}`
  have hK2 : 2 * Δ ^ (m + 2) = uP p * uP p * q + 2 * (Δ * Δ) + uP p * (Δ * d1) := by
    rw [← hq, hf]; ring
  have hODE : 2 * Δ * derivative (2 * Δ ^ (m + 2)) = 3 * d1 * (2 * Δ ^ (m + 2)) := by
    have hp2 : Δ ^ (m + 2) = Δ ^ (m + 1) * Δ := pow_succ Δ (m + 1)
    rw [derivative_mul, h2d, hK', hp2]
    linear_combination (2 * Δ ^ (m + 1) * Δ * d1) * hc'
  have hder : derivative (uP p * uP p * q + 2 * (Δ * Δ) + uP p * (Δ * d1)) =
      (-1 * uP p + uP p * -1) * q + uP p * uP p * q' + 2 * (d1 * Δ + Δ * d1) +
        (-1 * (Δ * d1) + uP p * (d1 * d1 + Δ * d2)) := by
    simp only [derivative_add, derivative_mul, h2d, derivative_uP, ← hd1, ← hd2, ← hq']
    ring
  rw [hK2, hder] at hODE
  have hmain : uP p * (Δ * (2 * Δ * d2 - d1 * d1 - 4 * q) +
      uP p * (2 * Δ * q' - 3 * d1 * q)) = 0 := by linear_combination hODE
  have hmain' := (mul_eq_zero.mp hmain).resolve_left uP_ne_zero
  have hLdeg : (Δ * (2 * Δ * d2 - d1 * d1 - 4 * q)).natDegree ≤ 10 := by
    refine (natDegree_mul_le_of_le hdeg (natDegree_sub_le_of_le (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le nd_two hdeg) hd2deg)
      (natDegree_mul_le_of_le hd1deg hd1deg))
      (natDegree_mul_le_of_le nd_four hqdeg))).trans ?_
    omega
  have hM : 2 * Δ * q' - 3 * d1 * q = 0 := by
    by_contra hM
    have h3 : uP p * (2 * Δ * q' - 3 * d1 * q) = -(Δ * (2 * Δ * d2 - d1 * d1 - 4 * q)) := by
      linear_combination hmain'
    have h4 := congrArg natDegree h3
    rw [natDegree_mul uP_ne_zero hM, natDegree_uP, natDegree_neg] at h4
    omega
  have hL : 2 * Δ * d2 - d1 * d1 - 4 * q = 0 := by
    rw [hM, mul_zero, add_zero] at hmain'
    exact (mul_eq_zero.mp hmain').resolve_left hΔ0
  refine ⟨q, hqdeg, by linear_combination (-1 : (ZMod p)[X]) * hL, ?_⟩
  rw [← hq']
  linear_combination hM

/-- **Lemma 23** (`lem:quartic`). -/
theorem quartic (hp : 17 ≤ p) (Δ : (ZMod p)[X]) (hdeg : Δ.natDegree ≤ 4)
    (hsq : ∀ t, IsSquare (Δ.eval t)) : ∃ (c : ZMod p) (G₀ : (ZMod p)[X]), Δ = C c * G₀ ^ 2 := by
  by_cases hΔ0 : Δ = 0
  · exact ⟨0, 0, by simp [hΔ0]⟩
  obtain ⟨q, hqdeg, hA, hB⟩ := stepanov (by omega) Δ hΔ0 hdeg hsq
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = derivative Δ := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = derivative d1 := ⟨_, rfl⟩
  rw [← hd1] at hA hB
  rw [← hd2] at hA
  have hd1deg : d1.natDegree ≤ 3 := by
    rw [hd1]; exact (natDegree_derivative_le Δ).trans (by omega)
  by_cases hq : q = 0
  · -- `2ΔΔ'' = Δ'²`
    have hA' : d1 * d1 = 2 * Δ * d2 := by
      rw [hq] at hA
      linear_combination hA
    have hw : derivative (d1 * d1) * Δ = d1 * d1 * derivative Δ := by
      rw [derivative_mul, ← hd1, ← hd2]
      linear_combination (-d1) * hA'
    obtain ⟨c, hc⟩ := wronskian_const (d1 * d1) Δ hΔ0
      ((natDegree_mul_le_of_le hd1deg hd1deg).trans_lt (by omega)) (by omega) hw
    by_cases hc0 : c = 0
    · have hd10 : d1 = 0 := by
        rw [hc0, C_0, zero_mul] at hc
        exact mul_self_eq_zero.mp hc
      obtain ⟨a, ha⟩ := wronskian_const Δ 1 one_ne_zero (by omega)
        (by rw [natDegree_one]; omega) (by rw [← hd1, hd10]; simp)
      exact ⟨a, 1, by rw [ha]; ring⟩
    · refine ⟨c⁻¹, d1, ?_⟩
      rw [pow_two, hc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  · -- `q² = c Δ³`
    have hw : derivative (q * q) * (Δ * Δ * Δ) = q * q * derivative (Δ * Δ * Δ) := by
      simp only [derivative_mul, ← hd1]
      linear_combination (q * Δ * Δ) * hB
    obtain ⟨c, hc⟩ := wronskian_const (q * q) (Δ * Δ * Δ)
      (mul_ne_zero (mul_ne_zero hΔ0 hΔ0) hΔ0)
      ((natDegree_mul_le_of_le hqdeg hqdeg).trans_lt (by omega))
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le hdeg hdeg) hdeg).trans_lt (by omega)) hw
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [C_0, zero_mul] at hc
      exact hq (mul_self_eq_zero.mp hc)
    have hdvd : Δ ^ 2 ∣ q ^ 2 := ⟨C c * Δ, by rw [pow_two, hc]; ring⟩
    obtain ⟨g, hg⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (two_ne_zero)).mp hdvd
    have hg2 : g * g = C c * Δ := by
      have h5 : (Δ * Δ) * (g * g) = (Δ * Δ) * (C c * Δ) := by
        rw [hg] at hc
        linear_combination hc
      exact mul_left_cancel₀ (mul_ne_zero hΔ0 hΔ0) h5
    refine ⟨c⁻¹, g, ?_⟩
    rw [pow_two, hg2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]

end

end IrrW

end IndexK
