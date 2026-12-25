/-
Lemma 12 (hyperbolas), part 2: the counting argument (Cauchy–Schwarz) and the analysis of the
orders of zeros and poles of `R_P^i R_{P'}^{i'}` (classification of the bad pairs).
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemH

/-- The counting step of the proof of Lemma 12. -/
lemma counting {α β : Type*} [DecidableEq α] [DecidableEq β] (J : Finset α) (Uc : Finset β)
    (W : α → Finset β) (partner : α → α)
    (w0 w1 I1 : ℝ) (hsub : ∀ P ∈ J, W P ⊆ Uc)
    (hw0 : ∀ P ∈ J, w0 ≤ ((W P).card : ℝ)) (hw1 : ∀ P ∈ J, ((W P).card : ℝ) ≤ w1)
    (hI : ∀ P ∈ J, ∀ P' ∈ J, P' ≠ P → P' ≠ partner P → ((W P ∩ W P').card : ℝ) ≤ I1)
    (hI1 : I1 ≤ w1) (hw0nn : 0 ≤ w0) (hU : Uc.card ≤ J.card) (hJ : 1 ≤ J.card) :
    w0 ^ 2 ≤ 2 * w1 + ((J.card : ℝ) - 2) * I1 := by
  have hj1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ
  have hA : (J.card : ℝ) * w0 ≤ ∑ P ∈ J, ((W P).card : ℝ) := by
    have h := Finset.card_nsmul_le_sum J (fun P => ((W P).card : ℝ)) w0 hw0
    rwa [nsmul_eq_mul] at h
  have hB : ∀ P ∈ J, ∑ P' ∈ J, ((W P ∩ W P').card : ℝ) ≤ 2 * w1 + ((J.card : ℝ) - 2) * I1 := by
    intro P hP
    have h1 : ∑ P' ∈ J, ((W P ∩ W P').card : ℝ) ≤
        ∑ P' ∈ J, (I1 + if (P' = P ∨ P' = partner P) then (w1 - I1) else 0) := by
      refine Finset.sum_le_sum fun P' hP' => ?_
      by_cases hs : P' = P ∨ P' = partner P
      · rw [if_pos hs]
        have h2 : ((W P ∩ W P').card : ℝ) ≤ ((W P).card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        linarith [hw1 P hP]
      · rw [if_neg hs]
        push Not at hs
        linarith [hI P hP P' hP' hs.1 hs.2]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((J.filter (fun P' => P' = P ∨ P' = partner P)).card : ℝ) ≤ 2 := by
      have h3 : (J.filter (fun P' => P' = P ∨ P' = partner P)) ⊆ {P, partner P} := by
        intro x hx
        simp only [Finset.mem_filter] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hx.2
      exact_mod_cast (Finset.card_le_card h3).trans Finset.card_le_two
    have h3 : 0 ≤ w1 - I1 := by linarith
    nlinarith
  have hC : (∑ u ∈ Uc, ∑ P ∈ J, if u ∈ W P then (1 : ℝ) else 0) = ∑ P ∈ J, ((W P).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub P hP)]
  have hD : (∑ u ∈ Uc, (∑ P ∈ J, if u ∈ W P then (1 : ℝ) else 0) ^ 2) =
      ∑ P ∈ J, ∑ P' ∈ J, ((W P ∩ W P').card : ℝ) := by
    have h1 : ∀ u, (∑ P ∈ J, if u ∈ W P then (1 : ℝ) else 0) ^ 2 =
        ∑ P ∈ J, ∑ P' ∈ J, if u ∈ W P ∩ W P' then (1 : ℝ) else 0 := by
      intro u
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun P' _ => ?_
      by_cases h1 : u ∈ W P <;> by_cases h2 : u ∈ W P' <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P' hP' => ?_
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr]
    exact Finset.inter_subset_left.trans (hsub P hP)
  have hCS : (∑ u ∈ Uc, ∑ P ∈ J, if u ∈ W P then (1 : ℝ) else 0) ^ 2 ≤
      (Uc.card : ℝ) * ∑ u ∈ Uc, (∑ P ∈ J, if u ∈ W P then (1 : ℝ) else 0) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hC, hD] at hCS
  have hE : ∑ P ∈ J, ∑ P' ∈ J, ((W P ∩ W P').card : ℝ) ≤
      (J.card : ℝ) * (2 * w1 + ((J.card : ℝ) - 2) * I1) := by
    have h := Finset.sum_le_sum hB
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hF0 : (0 : ℝ) ≤ ∑ P ∈ J, ∑ P' ∈ J, ((W P ∩ W P').card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hUj : (Uc.card : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hU
  have hjw : 0 ≤ (J.card : ℝ) * w0 := mul_nonneg (by linarith) hw0nn
  have h5 : ((J.card : ℝ) * w0) ^ 2 ≤
      (J.card : ℝ) * ((J.card : ℝ) * (2 * w1 + ((J.card : ℝ) - 2) * I1)) := by
    calc ((J.card : ℝ) * w0) ^ 2 ≤ (∑ P ∈ J, ((W P).card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hjw hA 2
      _ ≤ (Uc.card : ℝ) * ∑ P ∈ J, ∑ P' ∈ J, ((W P ∩ W P').card : ℝ) := hCS
      _ ≤ (J.card : ℝ) * ∑ P ∈ J, ∑ P' ∈ J, ((W P ∩ W P').card : ℝ) :=
          mul_le_mul_of_nonneg_right hUj hF0
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
  have hjpos : (0 : ℝ) < (J.card : ℝ) ^ 2 := by nlinarith
  have h6 : (J.card : ℝ) ^ 2 * w0 ^ 2 ≤
      (J.card : ℝ) ^ 2 * (2 * w1 + ((J.card : ℝ) - 2) * I1) := by
    calc (J.card : ℝ) ^ 2 * w0 ^ 2 = ((J.card : ℝ) * w0) ^ 2 := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 hjpos

section alg

variable {F : Type*} [Field F]

lemma div_eq_of {D b x : F} (hb : b ≠ 0) (h : x * b = D) : D / b = x := by
  rw [← h, mul_div_cancel_right₀ x hb]

lemma mul_eq_of_div {D b x : F} (hb : b ≠ 0) (h : D / b = x) : x * b = D := by
  rw [← h, div_mul_cancel₀ D hb]

lemma div_inj {D b b' : F} (hD : D ≠ 0) (h : D / b = D / b') : b = b' := by
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact inv_injective (mul_left_cancel₀ hD h)

end alg

lemma not_dvd_km1 {k i : ℕ} (hk : 1 ≤ k) (hi : 0 < i) (hik : i < k) : ¬ k ∣ (k - 1) * i := by
  intro h
  have h1 : (k - 1) * i + i = k * i := by
    calc (k - 1) * i + i = (k - 1 + 1) * i := by ring
      _ = k * i := by rw [Nat.sub_add_cancel hk]
  have h2 : k ∣ (k - 1) * i + i := h1 ▸ dvd_mul_right k i
  exact Nat.not_dvd_of_pos_of_lt hi hik ((Nat.dvd_add_right h).mp h2)

/-- Orders of zeros and poles of `R_P^i R_{P'}^{i'}`: unless `P' = (D/a, D/b)` (the bad
partner of `P = (b, a)`; division by `0` gives `0`), some total exponent is not divisible
by `k`. -/
lemma pair_nondiv {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) (D a b a' b' : ZMod p)
    (i i' : ℕ) (hi : i < k) (hi' : i' < k) (hii : ¬ (i = 0 ∧ i' = 0))
    (hD : D ≠ 0) (hab : a * b ≠ D) (hab' : a' * b' ≠ D) (ha : a ≠ a') (hb : b ≠ b')
    (h0 : ¬ (a = 0 ∧ b = 0)) (h0' : ¬ (a' = 0 ∧ b' = 0))
    (hbad : ¬ (a' = D / b ∧ b' = D / a)) :
    ∃ z : ZMod p, ¬ k ∣ ((if (0 : ZMod p) = z then i + i' else 0) + (if a = z then i else 0) +
      (if a' = z then i' else 0) + (if D / b = z then (if b = 0 then 0 else (k - 1) * i) else 0) +
      (if D / b' = z then (if b' = 0 then 0 else (k - 1) * i') else 0)) := by
  by_contra hcon
  push Not at hcon
  have hk1 : ((k - 1 : ℕ) : ZMod k) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]
    simp
  have key : ∀ z : ZMod p, ((if (0 : ZMod p) = z then (i : ZMod k) + (i' : ZMod k) else 0) +
      (if a = z then (i : ZMod k) else 0) + (if a' = z then (i' : ZMod k) else 0) +
      (if D / b = z then (if b = 0 then 0 else -(i : ZMod k)) else 0) +
      (if D / b' = z then (if b' = 0 then 0 else -(i' : ZMod k)) else 0)) = 0 := by
    intro z
    have h := (ZMod.natCast_eq_zero_iff _ k).mpr (hcon z)
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, hk1, neg_one_mul] at h
    exact h
  have fin : (i : ZMod k) = 0 → (i' : ZMod k) = 0 → False := by
    intro h1 h2
    apply hii
    exact ⟨Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ k).mp h1) hi,
      Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ k).mp h2) hi'⟩
  have hDba : ¬ D / b = a := by
    intro h
    by_cases hb0 : b = 0
    · rw [hb0, div_zero] at h
      exact h0 ⟨h.symm, hb0⟩
    · exact hab (mul_eq_of_div hb0 h)
  have hDb'a' : ¬ D / b' = a' := by
    intro h
    by_cases hb0 : b' = 0
    · rw [hb0, div_zero] at h
      exact h0' ⟨h.symm, hb0⟩
    · exact hab' (mul_eq_of_div hb0 h)
  have hbb : ¬ D / b = D / b' := fun h => hb (div_inj hD h)
  have hbb' : ¬ D / b' = D / b := fun h => hb (div_inj hD h).symm
  have haa : ¬ a = a' := ha
  have haa' : ¬ a' = a := fun h => ha h.symm
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := fun h => h0 ⟨ha0, h⟩
    have ha'0 : a' ≠ 0 := fun h => ha (ha0.trans h.symm)
    have hDb0 : D / b ≠ 0 := div_ne_zero hD hb0
    by_cases h1 : a' * b = D
    · have ha'eq : D / b = a' := div_eq_of hb0 h1
      by_cases hb'0 : b' = 0
      · exact hbad ⟨ha'eq.symm, by rw [hb'0, ha0, div_zero]⟩
      · have hDb'0 : D / b' ≠ 0 := div_ne_zero hD hb'0
        have e1 := key (D / b')
        rw [if_neg (show ¬ (0 : ZMod p) = D / b' from fun h => hDb'0 h.symm),
          if_neg (show ¬ a = D / b' from fun h => hDb'0 (h.symm.trans ha0)),
          if_neg (show ¬ a' = D / b' from fun h => hDb'a' h.symm),
          if_neg hbb, if_pos (rfl : D / b' = D / b'), if_neg hb'0] at e1
        have e2 := key a'
        rw [if_neg (show ¬ (0 : ZMod p) = a' from fun h => ha'0 h.symm),
          if_neg haa, if_pos (rfl : a' = a'), if_pos ha'eq, if_neg hb0, if_neg hDb'a'] at e2
        have hI' : (i' : ZMod k) = 0 := by simpa using e1
        rw [hI'] at e2
        have hI : (i : ZMod k) = 0 := by simpa using e2
        exact fin hI hI'
    · have hne : ¬ D / b = a' := fun h => h1 (mul_eq_of_div hb0 h)
      have e1 := key (D / b)
      rw [if_neg (show ¬ (0 : ZMod p) = D / b from fun h => hDb0 h.symm),
        if_neg (show ¬ a = D / b from fun h => hDb0 (h.symm.trans ha0)),
        if_neg (show ¬ a' = D / b from fun h => hne h.symm),
        if_pos (rfl : D / b = D / b), if_neg hb0, if_neg hbb'] at e1
      have e2 := key a'
      rw [if_neg (show ¬ (0 : ZMod p) = a' from fun h => ha'0 h.symm),
        if_neg haa, if_pos (rfl : a' = a'), if_neg hne, if_neg hDb'a'] at e2
      have hI : (i : ZMod k) = 0 := by simpa using e1
      have hI' : (i' : ZMod k) = 0 := by simpa using e2
      exact fin hI hI'
  · by_cases ha'0 : a' = 0
    · have hb'0 : b' ≠ 0 := fun h => h0' ⟨ha'0, h⟩
      have hDb'0 : D / b' ≠ 0 := div_ne_zero hD hb'0
      by_cases h1 : a * b' = D
      · have hbeq : D / b' = a := div_eq_of hb'0 h1
        by_cases hb0 : b = 0
        · refine hbad ⟨by rw [hb0, ha'0, div_zero], ?_⟩
          rw [mul_comm] at h1
          exact (div_eq_of ha0 h1).symm
        · have hDb0 : D / b ≠ 0 := div_ne_zero hD hb0
          have e1 := key (D / b)
          rw [if_neg (show ¬ (0 : ZMod p) = D / b from fun h => hDb0 h.symm),
            if_neg (show ¬ a = D / b from fun h => hDba h.symm),
            if_neg (show ¬ a' = D / b from fun h => hDb0 (h.symm.trans ha'0)),
            if_pos (rfl : D / b = D / b), if_neg hb0, if_neg hbb'] at e1
          have e2 := key a
          rw [if_neg (show ¬ (0 : ZMod p) = a from fun h => ha0 h.symm),
            if_pos (rfl : a = a), if_neg haa', if_neg hDba, if_pos hbeq, if_neg hb'0] at e2
          have hI : (i : ZMod k) = 0 := by simpa using e1
          rw [hI] at e2
          have hI' : (i' : ZMod k) = 0 := by simpa using e2
          exact fin hI hI'
      · have hne : ¬ D / b' = a := fun h => h1 (mul_eq_of_div hb'0 h)
        have e1 := key (D / b')
        rw [if_neg (show ¬ (0 : ZMod p) = D / b' from fun h => hDb'0 h.symm),
          if_neg (show ¬ a = D / b' from fun h => hne h.symm),
          if_neg (show ¬ a' = D / b' from fun h => hDb'0 (h.symm.trans ha'0)),
          if_neg hbb, if_pos (rfl : D / b' = D / b'), if_neg hb'0] at e1
        have e2 := key a
        rw [if_neg (show ¬ (0 : ZMod p) = a from fun h => ha0 h.symm),
          if_pos (rfl : a = a), if_neg haa', if_neg hDba, if_neg hne] at e2
        have hI' : (i' : ZMod k) = 0 := by simpa using e1
        have hI : (i : ZMod k) = 0 := by simpa using e2
        exact fin hI hI'
    · by_cases h1 : a * b' = D
      · by_cases h2 : a' * b = D
        · have hb0 : b ≠ 0 := by
            intro h
            rw [h, mul_zero] at h2
            exact hD h2.symm
          refine hbad ⟨(div_eq_of hb0 h2).symm, ?_⟩
          rw [mul_comm] at h1
          exact (div_eq_of ha0 h1).symm
        · have hne : ¬ D / b = a' := by
            intro h
            by_cases hb0 : b = 0
            · rw [hb0, div_zero] at h
              exact ha'0 h.symm
            · exact h2 (mul_eq_of_div hb0 h)
          have e1 := key a'
          rw [if_neg (show ¬ (0 : ZMod p) = a' from fun h => ha'0 h.symm),
            if_neg haa, if_pos (rfl : a' = a'), if_neg hne, if_neg hDb'a'] at e1
          have hI' : (i' : ZMod k) = 0 := by simpa using e1
          have e2 := key a
          have hterm : (if D / b' = a then (if b' = 0 then 0 else -(i' : ZMod k)) else 0) = 0 := by
            rw [hI']
            simp
          rw [if_neg (show ¬ (0 : ZMod p) = a from fun h => ha0 h.symm),
            if_pos (rfl : a = a), if_neg haa', if_neg hDba, hterm] at e2
          have hI : (i : ZMod k) = 0 := by simpa using e2
          exact fin hI hI'
      · have hne : ¬ D / b' = a := by
          intro h
          by_cases hb0 : b' = 0
          · rw [hb0, div_zero] at h
            exact ha0 h.symm
          · exact h1 (mul_eq_of_div hb0 h)
        have e1 := key a
        rw [if_neg (show ¬ (0 : ZMod p) = a from fun h => ha0 h.symm),
          if_pos (rfl : a = a), if_neg haa', if_neg hDba, if_neg hne] at e1
        have hI : (i : ZMod k) = 0 := by simpa using e1
        have e2 := key a'
        have hterm : (if D / b = a' then (if b = 0 then 0 else -(i : ZMod k)) else 0) = 0 := by
          rw [hI]
          simp
        rw [if_neg (show ¬ (0 : ZMod p) = a' from fun h => ha'0 h.symm),
          if_neg haa, if_pos (rfl : a' = a'), hterm, if_neg hDb'a'] at e2
        have hI' : (i' : ZMod k) = 0 := by simpa using e2
        exact fin hI hI'

end LemH
end IndexK
