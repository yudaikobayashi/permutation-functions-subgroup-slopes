/-
Lemma 25 (two lines), part 1: the algebraic ingredients.
* `newton`: Newton's identities, in the form used in the proof.
* `coeff_vanish`: a polynomial of degree `< e` vanishing on `C` is zero.
* `final`: the binomial identities and the final contradiction.
-/
import IndexK.Index4.Defs
import IndexK.Square

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace T1

/-- If the power sums of exponents `1, …, M` of `M + 1` elements vanish (and `1, …, M` are
invertible), the elements all have the same `(M+1)`-st power. -/
theorem newton {F : Type*} [Field F] {σ : Type*} [Fintype σ] (f : σ → F) (M : ℕ)
    (hN : Fintype.card σ = M + 1) (hchar : ∀ k : ℕ, 0 < k → k < M + 1 → (k : F) ≠ 0)
    (hps : ∀ n, 1 ≤ n → n < M + 1 → ∑ i, f i ^ n = 0) :
    ∃ ω : F, ∀ i, f i ^ (M + 1) = ω := by
  have hcard : Multiset.card ((Finset.univ : Finset σ).val.map f) = M + 1 := by
    rw [Multiset.card_map, ← hN]; rfl
  have hes : ∀ k, 0 < k → k < M + 1 → ((Finset.univ : Finset σ).val.map f).esymm k = 0 := by
    intro k hk0 hk
    have h := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum σ F k)
    have hev : ∀ n, MvPolynomial.eval f (MvPolynomial.esymm σ F n) =
        ((Finset.univ : Finset σ).val.map f).esymm n := fun n => by
      have h' := MvPolynomial.aeval_esymm_eq_multiset_esymm σ F n f
      simpa using h'
    have key : (k : F) * ((Finset.univ : Finset σ).val.map f).esymm k = (-1) ^ (k + 1) *
        ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1) ^ a.1 * ((Finset.univ : Finset σ).val.map f).esymm a.1 * ∑ i, f i ^ a.2 := by
      simpa [MvPolynomial.psum, hev] using h
    have hz : ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1) ^ a.1 * ((Finset.univ : Finset σ).val.map f).esymm a.1 * ∑ i, f i ^ a.2 = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
      rw [hps a.2 (by omega) (by omega), mul_zero]
    rw [hz, mul_zero] at key
    exact (mul_eq_zero.1 key).resolve_left (hchar k hk0 hk)
  refine ⟨-((-1) ^ (M + 1) * ((Finset.univ : Finset σ).val.map f).esymm (M + 1)), fun i => ?_⟩
  have hroot : ((((Finset.univ : Finset σ).val.map f).map fun t => X - C t).prod).eval (f i)
      = 0 := by
    rw [Polynomial.eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    refine ⟨X - C (f i), ?_, by simp⟩
    rw [Multiset.mem_map]
    exact ⟨f i, Multiset.mem_map_of_mem f (Finset.mem_univ_val i), rfl⟩
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, hcard, Finset.sum_range_succ,
    Finset.sum_range_succ'] at hroot
  simp only [eval_add, eval_finsetSum, eval_mul, eval_pow, eval_neg, eval_one, eval_C,
    eval_X] at hroot
  have hz : ∑ j ∈ Finset.range M, (-1) ^ (j + 1) *
      (((Finset.univ : Finset σ).val.map f).esymm (j + 1) * f i ^ (M + 1 - (j + 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hes (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega), zero_mul, mul_zero]
  rw [hz, Multiset.esymm_zero, Nat.sub_zero, Nat.sub_self] at hroot
  linear_combination hroot

section ZP

variable {p : ℕ} [Fact p.Prime]

theorem nz (n : ℕ) (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

theorem choose_nz {e : ℕ} (hp : p = 4 * e + 1) (n : ℕ) (hn : n ≤ 2 * e) :
    ((2 * e).choose n : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hpp : p.Prime := Fact.out
  have h2 : p ∣ (2 * e).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hn]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  have := (Nat.Prime.dvd_factorial hpp).1 h2
  omega

/-- A polynomial of degree `< e` which vanishes on `C = {z : z^e = 1}` is zero. -/
theorem coeff_vanish {e : ℕ} (hp : p = 4 * e + 1) (d : ℕ → ZMod p)
    (h : ∀ z : ZMod p, z ^ e = 1 → ∑ r ∈ Finset.range e, d r * z ^ r = 0) :
    ∀ r, r < e → d r = 0 := by
  intro r hr
  obtain ⟨ω, hω1, hω2⟩ := Sq.exists_root (p := p) 4 e (by norm_num) hp
  have hω0 : ω ≠ 0 := by
    rintro rfl
    have he0 : e ≠ 0 := by omega
    rw [zero_pow he0] at hω1
    exact zero_ne_one hω1
  have key : ∀ i j : ℕ, i ≤ j → j < e → ω ^ i = ω ^ j → i = j := by
    intro i j hij hj hE
    have h1 : ω ^ i * ω ^ (j - i) = ω ^ i * 1 := by
      rw [← pow_add, mul_one, Nat.add_sub_cancel' hij]; exact hE.symm
    have h2 := mul_left_cancel₀ (pow_ne_zero i hω0) h1
    have h3 := Nat.eq_zero_of_dvd_of_lt (hω2 _ h2) (by omega)
    omega
  have hinj : Set.InjOn (fun j : ℕ => ω ^ j) (Finset.range e : Set ℕ) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have hij' : ω ^ i = ω ^ j := hij
    rcases le_total i j with h | h
    · exact key i j h hj' hij'
    · exact (key j i h hi' hij'.symm).symm
  obtain ⟨R, hR⟩ : ∃ R : (ZMod p)[X], R = ∑ r ∈ Finset.range e, C (d r) * X ^ r := ⟨_, rfl⟩
  have hdeg : R.degree < (e : WithBot ℕ) := by
    rw [← Polynomial.mem_degreeLT, hR]
    exact Submodule.sum_mem _ fun i hi => Polynomial.mem_degreeLT.2
      ((Polynomial.degree_C_mul_X_pow_le i (d i)).trans_lt
        (by exact_mod_cast Finset.mem_range.1 hi))
  have hR0 : R = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      ((Finset.range e).image (fun j : ℕ => ω ^ j))
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]; exact hdeg
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [hR, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      exact h _ (by rw [← pow_mul, mul_comm, pow_mul, hω1, one_pow])
  have h4 := congrArg (fun q : (ZMod p)[X] => q.coeff r) hR0
  simp only [hR, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Finset.sum_ite_eq,
    Finset.mem_range, hr, ite_true] at h4
  exact h4

/-- The coefficient `π_n` of `(z - c₁)^{2e} - (z - c₂)^{2e}`. -/
noncomputable def piC (p e : ℕ) (c1 c2 : ZMod p) (n : ℕ) : ZMod p :=
  ((2 * e).choose n : ZMod p) * ((-c1) ^ (2 * e - n) - (-c2) ^ (2 * e - n))

theorem expand {e : ℕ} (c1 c2 z : ZMod p) :
    (z - c1) ^ (2 * e) - (z - c2) ^ (2 * e) =
      ∑ m ∈ Finset.range (2 * e + 1), piC p e c1 c2 m * z ^ m := by
  rw [sub_eq_add_neg z c1, sub_eq_add_neg z c2, add_pow, add_pow, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by unfold piC; ring

theorem fold {e : ℕ} (c1 c2 z : ZMod p) (hz : z ^ e = 1) :
    (z - c1) ^ (2 * e) - (z - c2) ^ (2 * e) =
      ∑ r ∈ Finset.range e, (piC p e c1 c2 r + piC p e c1 c2 (e + r)) * z ^ r := by
  rw [expand, Finset.sum_range_succ]
  have hlast : piC p e c1 c2 (2 * e) = 0 := by
    unfold piC
    rw [Nat.sub_self, pow_zero, pow_zero, sub_self, mul_zero]
  rw [hlast, zero_mul, add_zero]
  have hr : Finset.range (2 * e) = Finset.range (e + e) := by rw [two_mul]
  rw [hr, Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pow_add, hz]; ring

theorem rho_step {e : ℕ} (c1 c2 : ZMod p) (hρ : (-c1) ^ e = (-c2) ^ e) (m : ℕ)
    (hm1 : 1 ≤ m) (hm : m < e) (hmne : (-c1) ^ m ≠ (-c2) ^ m)
    (hπ : piC p e c1 c2 (e - m) + piC p e c1 c2 (e + (e - m)) = 0) :
    (-c1) ^ e * ((2 * e).choose (e - m) : ZMod p) + ((2 * e).choose m : ZMod p) = 0 := by
  unfold piC at hπ
  have x1 : 2 * e - (e - m) = e + m := by omega
  have x2 : 2 * e - (e + (e - m)) = m := by omega
  have x3 : (2 * e).choose (e + (e - m)) = (2 * e).choose m := by
    rw [show e + (e - m) = 2 * e - m by omega]
    exact Nat.choose_symm (by omega)
  rw [x1, x2, x3] at hπ
  simp only [pow_add] at hπ
  rw [← hρ] at hπ
  have h : ((-c1) ^ e * ((2 * e).choose (e - m) : ZMod p) + ((2 * e).choose m : ZMod p)) *
      ((-c1) ^ m - (-c2) ^ m) = 0 := by linear_combination hπ
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hmne)

/-- The binomial identities and the final contradiction of the proof of Lemma 25. -/
theorem final {e : ℕ} (hp : p = 4 * e + 1) (he : 4 ≤ e) (c1 c2 : ZMod p) (hc1 : c1 ≠ 0)
    (hne : c1 ≠ c2) (h0 : c1 ^ (2 * e) = c2 ^ (2 * e))
    (hπ : ∀ r, r < e → piC p e c1 c2 r + piC p e c1 c2 (e + r) = 0) : False := by
  obtain ⟨n, hn⟩ : ∃ n, e = n + 4 := ⟨e - 4, by omega⟩
  have hp0 : piC p e c1 c2 0 = 0 := by
    unfold piC
    rw [Nat.sub_zero, Even.neg_pow (even_two_mul e), Even.neg_pow (even_two_mul e), h0,
      sub_self, mul_zero]
  have hpe := hπ 0 (by omega)
  rw [hp0, zero_add, add_zero] at hpe
  unfold piC at hpe
  rw [show 2 * e - e = e by omega] at hpe
  have hρ : (-c1) ^ e = (-c2) ^ e :=
    sub_eq_zero.1 ((mul_eq_zero.1 hpe).resolve_left (choose_nz hp e (by omega)))
  have step : ∀ m : ℕ, 1 ≤ m → m < e → (-c1) ^ m ≠ (-c2) ^ m →
      (-c1) ^ e * ((2 * e).choose (e - m) : ZMod p) + ((2 * e).choose m : ZMod p) = 0 :=
    fun m h1 h2 h3 => rho_step c1 c2 hρ m h1 h2 h3 (hπ (e - m) (by omega))
  have z2 : (2 : ZMod p) ≠ 0 := by
    have := nz (p := p) 2 (by norm_num) (by omega); exact_mod_cast this
  have z4' : (4 : ZMod p) ≠ 0 := by
    have := nz (p := p) 4 (by norm_num) (by omega); exact_mod_cast this
  have z3 : (n : ZMod p) + 3 ≠ 0 := by
    have := nz (p := p) (n + 3) (by omega) (by omega); exact_mod_cast this
  have z4 : (n : ZMod p) + 4 ≠ 0 := by
    have := nz (p := p) (n + 4) (by omega) (by omega); exact_mod_cast this
  have z8 : (n : ZMod p) + 8 ≠ 0 := by
    have := nz (p := p) (n + 8) (by omega) (by omega); exact_mod_cast this
  have z9 : 2 * (n : ZMod p) + 9 ≠ 0 := by
    have := nz (p := p) (2 * n + 9) (by omega) (by omega); exact_mod_cast this
  have hEN : (e : ZMod p) = (n : ZMod p) + 4 := by rw [hn]; push_cast; ring
  have H1 := step 1 le_rfl (by omega)
    (by rw [pow_one, pow_one]; exact fun h => hne (neg_injective h))
  rw [show e - 1 = n + 3 by omega, Nat.choose_one_right] at H1
  push_cast at H1
  rw [hEN] at H1
  have I1 : (2 * e).choose (n + 3) * (n + 3) = (2 * e).choose (n + 2) * (n + 6) := by
    have h := Nat.choose_succ_right_eq (2 * e) (n + 2)
    rw [show 2 * e - (n + 2) = n + 6 by omega] at h
    exact h
  have I1' : ((2 * e).choose (n + 3) : ZMod p) * ((n : ZMod p) + 3) =
      ((2 * e).choose (n + 2) : ZMod p) * ((n : ZMod p) + 6) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) I1
      push_cast at h
      exact h
  have J2 : (2 * e).choose 2 * 2 = (2 * e) * (2 * n + 7) := by
    have h := Nat.choose_succ_right_eq (2 * e) 1
    rw [Nat.choose_one_right, show 2 * e - 1 = 2 * n + 7 by omega] at h
    exact h
  have J2' : ((2 * e).choose 2 : ZMod p) * 2 =
      2 * ((n : ZMod p) + 4) * (2 * (n : ZMod p) + 7) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) J2
    push_cast at h
    rw [hEN] at h
    exact h
  by_cases hsq : (-c1) ^ 2 = (-c2) ^ 2
  · have hc2 : c2 = -c1 := by
      have h : (c1 - c2) * (c1 + c2) = 0 := by linear_combination hsq
      have h' := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
      linear_combination h'
    have H3 := step 3 (by norm_num) (by omega) (by
      rw [hc2]
      intro h
      have h' : 2 * c1 ^ 3 = 0 := by linear_combination (-1 : ZMod p) * h
      rcases mul_eq_zero.1 h' with h2 | h3
      · exact z2 h2
      · exact hc1 ((pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).1 h3))
    rw [show e - 3 = n + 1 by omega] at H3
    have I2 : (2 * e).choose (n + 2) * (n + 2) = (2 * e).choose (n + 1) * (n + 7) := by
      have h := Nat.choose_succ_right_eq (2 * e) (n + 1)
      rw [show 2 * e - (n + 1) = n + 7 by omega] at h
      exact h
    have I2' : ((2 * e).choose (n + 2) : ZMod p) * ((n : ZMod p) + 2) =
        ((2 * e).choose (n + 1) : ZMod p) * ((n : ZMod p) + 7) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) I2
      push_cast at h
      exact h
    have J3 : (2 * e).choose 3 * 3 = (2 * e).choose 2 * (2 * n + 6) := by
      have h := Nat.choose_succ_right_eq (2 * e) 2
      rw [show 2 * e - 2 = 2 * n + 6 by omega] at h
      exact h
    have J3' : ((2 * e).choose 3 : ZMod p) * 3 =
        ((2 * e).choose 2 : ZMod p) * (2 * (n : ZMod p) + 6) := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) J3
      push_cast at h
      exact h
    have T : 4 * ((n : ZMod p) + 4) ^ 2 * ((n : ZMod p) + 3) * (2 * (n : ZMod p) + 9) *
        ((n : ZMod p) + 8) = 0 := by
      linear_combination
        6 * (((n : ZMod p) + 7) * ((n : ZMod p) + 6) * H3 +
          (-c1) ^ e * ((n : ZMod p) + 6) * I2' + (-c1) ^ e * ((n : ZMod p) + 2) * I1' -
          ((n : ZMod p) + 3) * ((n : ZMod p) + 2) * H1) -
        2 * ((n : ZMod p) + 7) * ((n : ZMod p) + 6) * J3' -
        ((n : ZMod p) + 7) * ((n : ZMod p) + 6) * (2 * (n : ZMod p) + 6) * J2'
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero z4' (pow_ne_zero 2 z4)) z3) z9)
      z8) T
  · have H2 := step 2 (by norm_num) (by omega) hsq
    rw [show e - 2 = n + 2 by omega] at H2
    have T : 2 * ((n : ZMod p) + 4) ^ 2 * (2 * (n : ZMod p) + 9) = 0 := by
      linear_combination
        2 * (((n : ZMod p) + 6) * H2 + (-c1) ^ e * I1' - ((n : ZMod p) + 3) * H1) -
        ((n : ZMod p) + 6) * J2'
    exact (mul_ne_zero (mul_ne_zero z2 (pow_ne_zero 2 z4)) z9) T

end ZP

end T1
end IndexK
