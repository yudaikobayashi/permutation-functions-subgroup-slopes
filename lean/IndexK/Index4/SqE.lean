/-
Lemma 4 for `k ≥ 2` (`lemmaSquare2`) and Lemma 24 (`lemmaE`) of the paper.
-/
import IndexK.Index4.Defs
import IndexK.Square
import IndexK.Inc.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace SqE

/-! ## Lemma 4 for `k ≥ 2` -/

/-- **Lemma 4** of the paper, for `k ≥ 2`. -/
theorem lemmaSquare2 (p k e : ℕ) [Fact p.Prime] : LemmaSquare2 p k e := by
  intro hk hp Γ hΓ t ht i hi hti
  have hpp : p.Prime := Fact.out
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      have := hpp.one_lt
      omega
    · exact h
  have h3 : 2 * e ≤ k * e := Nat.mul_le_mul_right e hk
  have hX : ∀ n, n < p - 1 → ∑ P ∈ Γ, P.1 ^ n = 0 := fun n hn =>
    Sq.sum_pow_of_injOn Γ hΓ.card Prod.fst (fun P hP Q hQ h => hΓ.x_inj P hP Q hQ h) n hn
  have hY : ∀ n, n < p - 1 → ∑ P ∈ Γ, P.2 ^ n = 0 := fun n hn =>
    Sq.sum_pow_of_injOn Γ hΓ.card Prod.snd (fun P hP Q hQ h => hΓ.y_inj P hP Q hQ h) n hn
  have hS : ∀ c : ZMod p, c ^ e = 1 → ∀ n, n < p - 1 →
      ∑ P ∈ Γ, (P.2 - c * P.1) ^ n = 0 := by
    intro c hc n hn
    refine Sq.sum_pow_of_injOn Γ hΓ.card (fun P => P.2 - c * P.1) ?_ n hn
    intro P hP Q hQ h
    by_contra hne
    have h' : P.2 - c * P.1 = Q.2 - c * Q.1 := h
    exact hΓ.slope P hP Q hQ hne c hc (by linear_combination -h')
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simpa using hY i (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simpa using hX t (by omega)
  have hn : t + i < p - 1 := by omega
  obtain ⟨ω, hω, hωd⟩ := Sq.exists_root (p := p) k e (by omega) hp
  have key : ∀ c : ZMod p, c ^ e = 1 →
      ∑ s ∈ Finset.range (t + i + 1), c ^ s * Sq.bco Γ (t + i) s = 0 := by
    intro c hc
    have h0 := hS c hc (t + i) hn
    have hexp : ∀ P : ZMod p × ZMod p, (P.2 - c * P.1) ^ (t + i) =
        ∑ s ∈ Finset.range (t + i + 1),
          c ^ s * ((-1) ^ s * ((t + i).choose s : ZMod p) * (P.1 ^ s * P.2 ^ (t + i - s))) := by
      intro P
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [neg_pow, mul_pow]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hexp P), Finset.sum_comm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Sq.bco, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ m ∈ Finset.range e, ∑ s ∈ Finset.range (t + i + 1),
      (ω ^ (s + e - t)) ^ m * Sq.bco Γ (t + i) s = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    have hm : (ω ^ m) ^ e = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
    have h2 := key (ω ^ m) hm
    calc ∑ s ∈ Finset.range (t + i + 1), (ω ^ (s + e - t)) ^ m * Sq.bco Γ (t + i) s
        = (ω ^ m) ^ (e - t) *
            ∑ s ∈ Finset.range (t + i + 1), (ω ^ m) ^ s * Sq.bco Γ (t + i) s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [show s + e - t = (e - t) + s by omega]
          ring
      _ = 0 := by rw [h2, mul_zero]
  rw [Finset.sum_comm] at h1
  rw [Finset.sum_eq_single t ?_ ?_] at h1
  · rw [Nat.add_sub_cancel_left, hω] at h1
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have he0 : (e : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd he hd
      omega
    have hch : ((t + i).choose t : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have h5 : p ∣ (t + i).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right t i)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := (Nat.Prime.dvd_factorial hpp).1 h5
      omega
    rw [Sq.bco, Nat.add_sub_cancel_left] at h1
    have h6 := (mul_eq_zero.1 h1).resolve_left he0
    exact (mul_eq_zero.1 h6).resolve_left (mul_ne_zero (pow_ne_zero _ (by simp)) hch)
  · intro s hs hst
    rw [Finset.mem_range] at hs
    rw [← Finset.sum_mul]
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have hb : Sq.bco Γ (t + i) 0 = 0 := by
        simp [Sq.bco, hY (t + i) hn]
      rw [hb, mul_zero]
    rcases eq_or_ne s (t + i) with rfl | hsn
    · have hb : Sq.bco Γ (t + i) (t + i) = 0 := by
        simp [Sq.bco, hX (t + i) hn]
      rw [hb, mul_zero]
    have hne : ω ^ (s + e - t) ≠ 1 := by
      intro h
      obtain ⟨q, hq⟩ := hωd _ h
      rcases q with _ | _ | q
      · omega
      · omega
      · have h2 : e * 2 ≤ e * (q + 1 + 1) := Nat.mul_le_mul_left e (by omega)
        omega
    have hx : (ω ^ (s + e - t)) ^ e = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
    have hg := geom_sum_mul (ω ^ (s + e - t)) e
    rw [hx, sub_self] at hg
    rw [(mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hne), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-! ## Lemma 24 -/

section E

variable {F : Type*} [Field F]

/-- `∏_{P ∈ E₁} (x - x_P) ∏_{P ∈ E₂} (y - y_P)`. -/
noncomputable def gpoly (E₁ E₂ : Finset (F × F)) : F[X][Y] :=
  C (∏ P ∈ E₁, (X - C P.1)) * (∏ P ∈ E₂, (X - C P.2)).map C

theorem natDegree_prodX (E : Finset (F × F)) (f : F × F → F) :
    (∏ P ∈ E, (X - C (f P))).natDegree ≤ E.card :=
  (natDegree_prod_le _ _).trans (le_of_eq (by simp))

theorem gpoly_mem (E₁ E₂ : Finset (F × F)) {A B : ℕ} (h1 : E₁.card < A) (h2 : E₂.card < B) :
    gpoly E₁ E₂ ∈ PolLT F A B := by
  rw [IncP.mem_PolLT]
  have d1 := natDegree_prodX E₁ Prod.fst
  have d2 := natDegree_prodX E₂ Prod.snd
  constructor
  · intro j hj
    rw [gpoly, coeff_C_mul, coeff_map, coeff_eq_zero_of_natDegree_lt (by omega), map_zero,
      mul_zero]
  · intro j k hk
    rw [gpoly, coeff_C_mul, coeff_map, coeff_mul_C, coeff_eq_zero_of_natDegree_lt (by omega),
      zero_mul]

theorem gpoly_eval (E₁ E₂ : Finset (F × F)) (x y : F) :
    (gpoly E₁ E₂).evalEval x y = (∏ P ∈ E₁, (x - P.1)) * ∏ P ∈ E₂, (y - P.2) := by
  rw [gpoly, evalEval_mul, evalEval_C, evalEval_map_C, eval_prod, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

/-- Lemma 24 (2), from the vanishing of the power sums on the square. -/
theorem card_bound {e : ℕ} {Γ : Finset (F × F)} (hx : XInj Γ) (hy : YInj Γ)
    (hsq : ∀ t ≤ e, ∀ i ≤ e, ∑ P ∈ Γ, P.1 ^ t * P.2 ^ i = 0)
    {α β : ℕ} (hα : α ≤ e) (hβ : β ≤ e) {Q : F[X][Y]} (hQ : Q ∈ PolLT F (α + 1) (β + 1))
    (hne : (nonzerosOn Γ Q).Nonempty) : 2 * e + 2 ≤ (nonzerosOn Γ Q).card + α + β := by
  by_contra hlt
  obtain ⟨P0, hP0⟩ := hne
  have hP0' : P0 ∈ Γ ∧ Q.evalEval P0.1 P0.2 ≠ 0 := by
    simpa [nonzerosOn] using hP0
  have hcE : ((nonzerosOn Γ Q).erase P0).card = (nonzerosOn Γ Q).card - 1 :=
    Finset.card_erase_of_mem hP0
  obtain ⟨E1, hE1, hc1⟩ := Finset.exists_subset_card_eq
    (min_le_left ((nonzerosOn Γ Q).erase P0).card (e - α))
  have hc2 := Finset.card_sdiff_add_card_eq_card hE1
  have hpos := Finset.card_pos.2 ⟨P0, hP0⟩
  have hmin : E1.card ≤ e - α := hc1 ▸ min_le_right _ _
  have hmin' : E1.card = ((nonzerosOn Γ Q).erase P0).card ∨ E1.card = e - α := by
    rw [hc1]; exact min_choice _ _
  have hg : gpoly E1 (((nonzerosOn Γ Q).erase P0) \ E1) ∈ PolLT F (e - α + 1) (e - β + 1) :=
    gpoly_mem _ _ (by omega) (by omega)
  have h0 := Sq.orth_sum hsq hQ hg (by omega) (by omega)
  have h0' : ∑ P ∈ Γ, Q.evalEval P.1 P.2 *
      (gpoly E1 (((nonzerosOn Γ Q).erase P0) \ E1)).evalEval P.1 P.2 = 0 :=
    (Finset.sum_coe_sort Γ (fun P : F × F => Q.evalEval P.1 P.2 *
      (gpoly E1 (((nonzerosOn Γ Q).erase P0) \ E1)).evalEval P.1 P.2)).symm.trans h0
  have hmemE : ∀ P, P ∈ (nonzerosOn Γ Q).erase P0 → P ≠ P0 ∧ P ∈ Γ := by
    intro P hP
    rw [Finset.mem_erase] at hP
    exact ⟨hP.1, (Finset.mem_filter.1 hP.2).1⟩
  rw [Finset.sum_eq_single P0] at h0'
  · rw [gpoly_eval] at h0'
    rcases mul_eq_zero.1 h0' with h | h
    · exact hP0'.2 h
    · rcases mul_eq_zero.1 h with h | h
      · obtain ⟨P, hP, hz⟩ := Finset.prod_eq_zero_iff.1 h
        obtain ⟨hne, hPΓ⟩ := hmemE P (hE1 hP)
        exact hne (hx P hPΓ P0 hP0'.1 (sub_eq_zero.1 hz).symm)
      · obtain ⟨P, hP, hz⟩ := Finset.prod_eq_zero_iff.1 h
        obtain ⟨hne, hPΓ⟩ := hmemE P (Finset.mem_sdiff.1 hP).1
        exact hne (hy P hPΓ P0 hP0'.1 (sub_eq_zero.1 hz).symm)
  · intro P hP hPne
    by_cases hQP : Q.evalEval P.1 P.2 = 0
    · rw [hQP, zero_mul]
    · have hPE : P ∈ (nonzerosOn Γ Q).erase P0 :=
        Finset.mem_erase.2 ⟨hPne, Finset.mem_filter.2 ⟨hP, hQP⟩⟩
      rw [gpoly_eval]
      by_cases hP1 : P ∈ E1
      · rw [Finset.prod_eq_zero (f := fun R : F × F => P.1 - R.1) hP1 (sub_self _), zero_mul,
          mul_zero]
      · rw [Finset.prod_eq_zero (f := fun R : F × F => P.2 - R.2)
          (Finset.mem_sdiff.2 ⟨hPE, hP1⟩) (sub_self _), mul_zero, mul_zero]
  · intro h
    exact absurd hP0'.1 h

/-- The polynomial `a x + b y + c`. -/
noncomputable def lineQ (a b c : F) : F[X][Y] := C (C c + C a * X) + C (C b) * X

theorem lineQ_eval (a b c x y : F) : (lineQ a b c).evalEval x y = a * x + b * y + c := by
  have h : (lineQ a b c).evalEval x y = c + a * x + b * y := by
    simp [lineQ, evalEval]
  rw [h]; ring

theorem lineQ_mem (a b c : F) : lineQ a b c ∈ PolLT F (1 + 1) (1 + 1) := by
  rw [IncP.mem_PolLT]
  constructor
  · intro j hj
    rw [lineQ, coeff_add, coeff_C, coeff_C_mul, coeff_X, if_neg (by omega), if_neg (by omega),
      mul_zero, add_zero]
  · intro j k hk
    rw [lineQ, coeff_add, coeff_C, coeff_C_mul, coeff_X]
    have hk0 : k ≠ 0 := by omega
    have hk1 : (1 : ℕ) ≠ k := by omega
    split_ifs <;> simp [coeff_C, coeff_X, hk0, hk1]

end E

/-- **Lemma 24** of the paper. -/
theorem lemmaE (p k e : ℕ) [Fact p.Prime] : LemmaE p k e := by
  intro hk hp Γ hΓ
  have hpp : p.Prime := Fact.out
  have hsq := Sq.lemmaSquare p k e hk hp Γ hΓ
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      have := hpp.one_lt
      omega
    · exact h
  have h3 : 3 * e ≤ k * e := Nat.mul_le_mul_right e hk
  refine ⟨?_, ?_⟩
  · intro α hα β hβ Q hQ
    refine ⟨?_, fun hne => card_bound hΓ.x_inj hΓ.y_inj hsq hα hβ hQ hne⟩
    intro g hg
    exact (Finset.sum_coe_sort Γ (fun P : ZMod p × ZMod p =>
      Q.evalEval P.1 P.2 * g.evalEval P.1 P.2)).symm.trans
        (Sq.orth_sum hsq hQ hg (by omega) (by omega))
  · intro a b c hab hnot
    have hsum : (Γ.filter (fun P => OnLine a b c P)).card +
        (Γ.filter (fun P => ¬ OnLine a b c P)).card = Γ.card :=
      Finset.card_filter_add_card_filter_not _
    rw [hΓ.card] at hsum
    by_cases ha : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.2 ha)
      have h1 : (Γ.filter (fun P => OnLine a b c P)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro P hP P' hP'
        rw [Finset.mem_filter] at hP hP'
        have e1 : a * P.1 + b * P.2 + c = 0 := hP.2
        have e2 : a * P'.1 + b * P'.2 + c = 0 := hP'.2
        rw [ha] at e1 e2
        have e3 : b * (P.2 - P'.2) = 0 := by linear_combination e1 - e2
        exact hΓ.y_inj P hP.1 P' hP'.1
          (sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left hb))
      omega
    by_cases hb : b = 0
    · have h1 : (Γ.filter (fun P => OnLine a b c P)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro P hP P' hP'
        rw [Finset.mem_filter] at hP hP'
        have e1 : a * P.1 + b * P.2 + c = 0 := hP.2
        have e2 : a * P'.1 + b * P'.2 + c = 0 := hP'.2
        rw [hb] at e1 e2
        have e3 : a * (P.1 - P'.1) = 0 := by linear_combination e1 - e2
        exact hΓ.x_inj P hP.1 P' hP'.1
          (sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left ha))
      omega
    · have hEq : nonzerosOn Γ (lineQ a b c) = Γ.filter (fun P => ¬ OnLine a b c P) := by
        ext P
        unfold nonzerosOn
        simp only [Finset.mem_filter, lineQ_eval]
        exact Iff.rfl
      have hne : (nonzerosOn Γ (lineQ a b c)).Nonempty := by
        rw [hEq]
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hnot
        intro P hP
        by_contra hPn
        have : P ∈ Γ.filter (fun P => ¬ OnLine a b c P) := Finset.mem_filter.2 ⟨hP, hPn⟩
        rw [h] at this
        exact absurd this (Finset.notMem_empty _)
      have := card_bound hΓ.x_inj hΓ.y_inj hsq (α := 1) (β := 1) (by omega) (by omega)
        (lineQ_mem a b c) hne
      rw [hEq] at this
      omega

#print axioms lemmaSquare2
#print axioms lemmaE

end SqE
end IndexK
