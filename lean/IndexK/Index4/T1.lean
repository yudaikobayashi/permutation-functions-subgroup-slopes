/-
Lemma 25 (two lines) of the paper: `lemmaT1`.

If `Γ` (with property (P), `p = 4e + 1`, `e ≥ 4`) is contained in the union of two lines, then
it is contained in one of them.  The proof uses Lemma 24 (`LemmaE p 4 e`) as a hypothesis.
-/
import IndexK.Index4.T1.Part2
import IndexK.Inc.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace T1

/-! ## The polynomials used with Lemma 24 (1) -/

section Pol

variable {F : Type*} [Field F]

theorem mono_mem (s t A B : ℕ) (hs : s < A) (ht : t < B) :
    (C (X ^ s) * X ^ t : F[X][Y]) ∈ PolLT F A B := by
  rw [IncP.mem_PolLT]
  constructor
  · intro j hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro j k hk
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_X_pow, if_neg (by omega)]
    · rw [coeff_zero]

theorem mono_eval (s t : ℕ) (x y : F) :
    (C (X ^ s) * X ^ t : F[X][Y]).evalEval x y = x ^ s * y ^ t := by
  rw [evalEval_mul, evalEval_pow, evalEval_C, evalEval_X, eval_pow, eval_X]

theorem phi_mem (a b : F) : phi (X - C a) (C b) ∈ PolLT F (1 + 1) (1 + 1) := by
  rw [IncP.mem_PolLT]
  constructor
  · intro j hj
    have hA : (X - C a : F[X]).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_X_sub_C_le a) (by omega))
    have hB : (C b : F[X]).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; omega)
    unfold phi
    rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, hA, hB, map_zero, mul_zero, add_zero]
  · intro j k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 + 1 := ⟨k - 2, by omega⟩
    unfold phi
    rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_add, coeff_X_mul, coeff_C, coeff_C,
      if_neg (by omega), if_neg (by omega), add_zero]

end Pol

variable {p : ℕ} [Fact p.Prime]

/-! ## Lines in slope form -/

theorem online_iff (m d : ZMod p) (P : ZMod p × ZMod p) :
    OnLine (-m) 1 (-d) P ↔ P.2 = m * P.1 + d := by
  unfold OnLine
  constructor <;> intro h <;> linear_combination h

theorem online_slope {a b c : ZMod p} (hb : b ≠ 0) (P : ZMod p × ZMod p) :
    OnLine a b c P ↔ P.2 = (-a * b⁻¹) * P.1 + (-c * b⁻¹) := by
  have hb' : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  unfold OnLine
  constructor
  · intro h
    linear_combination b⁻¹ * h - P.2 * hb'
  · intro h
    linear_combination b * h - (a * P.1 + c) * hb'

/-- A line through two points of `Γ` is not vertical. -/
theorem bne {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) {a b c : ZMod p}
    (hab : a ≠ 0 ∨ b ≠ 0) {P Q : ZMod p × ZMod p} (hP : P ∈ Γ) (hQ : Q ∈ Γ) (hne : P ≠ Q)
    (h1 : OnLine a b c P) (h2 : OnLine a b c Q) : b ≠ 0 := by
  rintro rfl
  have ha : a ≠ 0 := hab.resolve_right (not_not.2 rfl)
  unfold OnLine at h1 h2
  have h : a * (P.1 - Q.1) = 0 := by linear_combination h1 - h2
  exact hne (hΓ.x_inj P hP Q hQ (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha)))

/-- Lemma 24, last statement, for the line `y = m x + d`. -/
theorem line_off {e : ℕ} (hE : LemmaE p 4 e) (hp : p = 4 * e + 1)
    {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (m d : ZMod p)
    (hn : ∃ P ∈ Γ, P.2 ≠ m * P.1 + d) :
    2 * e ≤ (Γ.filter (fun P => P.2 ≠ m * P.1 + d)).card := by
  have h := (hE (by norm_num) hp Γ hΓ).2 (-m) 1 (-d) (Or.inr one_ne_zero) (by
    intro h
    obtain ⟨P, hP, hne⟩ := hn
    exact hne ((online_iff m d P).1 (h P hP)))
  have heq : Γ.filter (fun P => ¬ OnLine (-m) 1 (-d) P) =
      Γ.filter (fun P => P.2 ≠ m * P.1 + d) :=
    Finset.filter_congr (fun P _ => not_congr (online_iff m d P))
  rw [heq] at h
  exact h

/-- Lemma 24 (1), for the line `y = m x + d` and the monomial `x^s y^t`. -/
theorem line_sum {e : ℕ} (hE : LemmaE p 4 e) (hp : p = 4 * e + 1) (he : 4 ≤ e)
    {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (m d : ZMod p) (s t : ℕ) (hs : s < e)
    (ht : t < e) : ∑ P ∈ Γ, (P.2 - m * P.1 - d) * (P.1 ^ s * P.2 ^ t) = 0 := by
  have h := ((hE (by norm_num) hp Γ hΓ).1 1 (by omega) 1 (by omega)
    (phi (X - C d) (C (-m))) (phi_mem d (-m))).1
    (C (X ^ s) * X ^ t) (mono_mem s t (e - 1 + 1) (e - 1 + 1) (by omega) (by omega))
  rw [← h]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [evalEval_phi, mono_eval, eval_sub, eval_X, eval_C, eval_C]
  ring

theorem line_off0 {e : ℕ} (hE : LemmaE p 4 e) (hp : p = 4 * e + 1)
    {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (m : ZMod p)
    (hn : ∃ P ∈ Γ, P.2 ≠ m * P.1) :
    2 * e ≤ (Γ.filter (fun P => P.2 ≠ m * P.1)).card := by
  have h := line_off hE hp hΓ m 0 (by simpa only [add_zero] using hn)
  simpa only [add_zero] using h

theorem line_sum0 {e : ℕ} (hE : LemmaE p 4 e) (hp : p = 4 * e + 1) (he : 4 ≤ e)
    {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (m : ZMod p) (s t : ℕ) (hs : s < e)
    (ht : t < e) : ∑ P ∈ Γ, (P.2 - m * P.1) * (P.1 ^ s * P.2 ^ t) = 0 := by
  have h := line_sum hE hp he hΓ m 0 s t hs ht
  simpa only [sub_zero] using h

/-! ## Translations -/

/-- Property (P) is invariant under translations. -/
theorem tr_propP {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (x0 y0 : ZMod p) :
    PropP p e (Γ.image (fun P : ZMod p × ZMod p => (P.1 - x0, P.2 - y0))) := by
  have hinj : Function.Injective (fun P : ZMod p × ZMod p => (P.1 - x0, P.2 - y0)) := by
    intro P Q h
    have h1 : P.1 - x0 = Q.1 - x0 := congrArg Prod.fst h
    have h2 : P.2 - y0 = Q.2 - y0 := congrArg Prod.snd h
    exact Prod.ext (sub_left_injective h1) (sub_left_injective h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, hΓ.card]
  · intro P' hP' Q' hQ' h
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    have h1 : P.1 - x0 = Q.1 - x0 := h
    rw [hΓ.x_inj P hP Q hQ (sub_left_injective h1)]
  · intro P' hP' Q' hQ' h
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    have h1 : P.2 - y0 = Q.2 - y0 := h
    rw [hΓ.y_inj P hP Q hQ (sub_left_injective h1)]
  · intro P' hP' Q' hQ' hne c hc h
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    have h1 : (Q.2 - y0) - (P.2 - y0) = c * ((Q.1 - x0) - (P.1 - x0)) := h
    exact hΓ.slope P hP Q hQ (fun hPQ => hne (by rw [hPQ])) c hc (by linear_combination h1)

/-! ## Two lines in slope form -/

theorem slope_form {e : ℕ} (hE : LemmaE p 4 e) (hp : p = 4 * e + 1) (he : 4 ≤ e)
    (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ) (m1 d1 m2 d2 : ZMod p)
    (hcov : ∀ P ∈ Γ, P.2 = m1 * P.1 + d1 ∨ P.2 = m2 * P.1 + d2)
    (hn1 : ∃ P ∈ Γ, P.2 ≠ m1 * P.1 + d1) (hn2 : ∃ P ∈ Γ, P.2 ≠ m2 * P.1 + d2) : False := by
  by_cases hm : m1 = m2
  · -- parallel lines
    subst hm
    have hd : d1 ≠ d2 := by
      rintro rfl
      obtain ⟨P, hP, hne⟩ := hn1
      rcases hcov P hP with h | h <;> exact hne h
    have hoff := line_off hE hp hΓ m1 d1 hn1
    have h := line_sum hE hp he hΓ m1 d1 0 0 (by omega) (by omega)
    have hside : ∀ P ∈ Γ, (P.2 - m1 * P.1 - d1) * (P.1 ^ 0 * P.2 ^ 0) ≠ 0 →
        P.2 ≠ m1 * P.1 + d1 := by
      intro P _ hne0 heq
      exact hne0 (by rw [heq]; ring)
    have h' : ∑ P ∈ Γ.filter (fun P => P.2 ≠ m1 * P.1 + d1),
        (P.2 - m1 * P.1 - d1) * (P.1 ^ 0 * P.2 ^ 0) = 0 :=
      (Finset.sum_filter_of_ne hside).trans h
    have h2 : ∑ _P ∈ Γ.filter (fun P => P.2 ≠ m1 * P.1 + d1), (d2 - d1) = 0 := by
      rw [← h']
      refine Finset.sum_congr rfl fun P hP => ?_
      obtain ⟨hPΓ, hPoff⟩ := Finset.mem_filter.1 hP
      have hon := (hcov P hPΓ).resolve_left hPoff
      rw [hon]; ring
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    obtain ⟨R, hR, hRne⟩ := hn2
    have hRon : R.2 = m1 * R.1 + d1 := (hcov R hR).resolve_right hRne
    have hsub : Γ.filter (fun P => P.2 ≠ m1 * P.1 + d1) ⊆ Γ.erase R := fun P hP =>
      Finset.mem_erase.2 ⟨fun hPR => (Finset.mem_filter.1 hP).2 (by rw [hPR]; exact hRon),
        (Finset.mem_filter.1 hP).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hR, hΓ.card] at hle
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact nz _ (by omega) (by omega) h3
    · exact hd (sub_eq_zero.1 h3).symm
  · -- the lines meet in one point; translate it to the origin
    have hm' : m1 - m2 ≠ 0 := sub_ne_zero.2 hm
    obtain ⟨x0, hx0⟩ : ∃ x0 : ZMod p, x0 * (m1 - m2) = d2 - d1 := ⟨_, div_mul_cancel₀ _ hm'⟩
    have hΓ' := tr_propP hΓ x0 (m1 * x0 + d1)
    obtain ⟨Γ', hΓ'def⟩ : ∃ Γ', Γ' =
        Γ.image (fun P : ZMod p × ZMod p => (P.1 - x0, P.2 - (m1 * x0 + d1))) := ⟨_, rfl⟩
    rw [← hΓ'def] at hΓ'
    have hmem : ∀ P ∈ Γ, ((P.1 - x0, P.2 - (m1 * x0 + d1)) : ZMod p × ZMod p) ∈ Γ' := by
      intro P hP
      rw [hΓ'def]
      exact Finset.mem_image.2 ⟨P, hP, rfl⟩
    have hcov' : ∀ P' ∈ Γ', P'.2 = m1 * P'.1 ∨ P'.2 = m2 * P'.1 := by
      intro P' hP'
      rw [hΓ'def] at hP'
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
      rcases hcov P hP with h | h
      · left
        show P.2 - (m1 * x0 + d1) = m1 * (P.1 - x0)
        rw [h]; ring
      · right
        show P.2 - (m1 * x0 + d1) = m2 * (P.1 - x0)
        rw [h]; linear_combination (-1 : ZMod p) * hx0
    have hn1' : ∃ P' ∈ Γ', P'.2 ≠ m1 * P'.1 := by
      obtain ⟨P, hP, hne⟩ := hn1
      refine ⟨_, hmem P hP, fun h => hne ?_⟩
      have h1 : P.2 - (m1 * x0 + d1) = m1 * (P.1 - x0) := h
      linear_combination h1
    have hn2' : ∃ P' ∈ Γ', P'.2 ≠ m2 * P'.1 := by
      obtain ⟨P, hP, hne⟩ := hn2
      refine ⟨_, hmem P hP, fun h => hne ?_⟩
      have h1 : P.2 - (m1 * x0 + d1) = m2 * (P.1 - x0) := h
      linear_combination h1 + hx0
    exact core hp he Γ' hΓ' m1 m2 hm hcov' (line_off0 hE hp hΓ' m1 hn1')
      (line_off0 hE hp hΓ' m2 hn2') (fun s t hs ht => line_sum0 hE hp he hΓ' m1 s t hs ht)

/-! ## Lemma 25 -/

/-- **Lemma 25** of the paper (two lines). -/
theorem lemmaT1 (p e : ℕ) [Fact p.Prime] (hE : LemmaE p 4 e) : LemmaT1 p e := by
  intro hp he Γ hΓ a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂ hcov
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  have hE' := hE (by norm_num) hp Γ hΓ
  have n1 := hE'.2 a₁ b₁ c₁ h₁ hA
  have n2 := hE'.2 a₂ b₂ c₂ h₂ hB
  -- the lines are not vertical
  have hb2 : b₂ ≠ 0 := by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.1
      (show 1 < (Γ.filter (fun P => ¬ OnLine a₁ b₁ c₁ P)).card by omega)
    obtain ⟨hPΓ, hPoff⟩ := Finset.mem_filter.1 hP
    obtain ⟨hQΓ, hQoff⟩ := Finset.mem_filter.1 hQ
    exact bne hΓ h₂ hPΓ hQΓ hPQ ((hcov P hPΓ).resolve_left hPoff)
      ((hcov Q hQΓ).resolve_left hQoff)
  have hb1 : b₁ ≠ 0 := by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.1
      (show 1 < (Γ.filter (fun P => ¬ OnLine a₂ b₂ c₂ P)).card by omega)
    obtain ⟨hPΓ, hPoff⟩ := Finset.mem_filter.1 hP
    obtain ⟨hQΓ, hQoff⟩ := Finset.mem_filter.1 hQ
    exact bne hΓ h₁ hPΓ hQΓ hPQ ((hcov P hPΓ).resolve_right hPoff)
      ((hcov Q hQΓ).resolve_right hQoff)
  refine slope_form hE hp he Γ hΓ (-a₁ * b₁⁻¹) (-c₁ * b₁⁻¹) (-a₂ * b₂⁻¹) (-c₂ * b₂⁻¹)
    (fun P hP => (hcov P hP).imp (online_slope hb1 P).1 (online_slope hb2 P).1) ?_ ?_
  · by_contra h
    exact hA fun P hP => by_contra fun hn => h ⟨P, hP, fun hh => hn ((online_slope hb1 P).2 hh)⟩
  · by_contra h
    exact hB fun P hP => by_contra fun hn => h ⟨P, hP, fun hh => hn ((online_slope hb2 P).2 hh)⟩

end T1
end IndexK

#print axioms IndexK.T1.lemmaT1
