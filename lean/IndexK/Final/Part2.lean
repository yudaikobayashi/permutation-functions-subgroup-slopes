/-
Proof of Theorem 1 from the lemmas, part 2: the real inequalities and the uniform bound
for the absolutely irreducible factors.
-/
import IndexK.Final.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Fin

noncomputable section

/-! ## Real inequalities -/

lemma real_setup {p k : ℕ} (hk : 3 ≤ k) (hp : k ^ 10 < p) :
    (3 : ℝ) ≤ k ∧ (k : ℝ) ^ 5 < Real.sqrt p ∧ Real.sqrt p * Real.sqrt p = p := by
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hss : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  refine ⟨hK, ?_, hss⟩
  by_contra h
  rw [not_lt] at h
  have h1 := mul_self_le_mul_self (Real.sqrt_nonneg (p : ℝ)) h
  have hp' : (k : ℝ) ^ 10 < p := by exact_mod_cast hp
  have h2 : (k : ℝ) ^ 5 * (k : ℝ) ^ 5 = (k : ℝ) ^ 10 := by ring
  linarith

lemma K_facts (K s : ℝ) (hK : 3 ≤ K) (hs : K ^ 5 < s) :
    9 ≤ K ^ 2 ∧ 27 ≤ K ^ 3 ∧ 81 * K ≤ K ^ 5 ∧ 27 * K ^ 2 < s ∧ 9 * K ^ 3 < s ∧ 243 < s := by
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have h2 : (9 : ℝ) ≤ K ^ 2 := by nlinarith
  have h3 : (27 : ℝ) ≤ K ^ 3 := by
    have := mul_le_mul h2 hK (by norm_num) (sq_nonneg K)
    have e : K ^ 2 * K = K ^ 3 := by ring
    linarith
  have h4 : (81 : ℝ) ≤ K ^ 4 := by
    have := mul_le_mul h2 h2 (by norm_num) (sq_nonneg K)
    have e : K ^ 2 * K ^ 2 = K ^ 4 := by ring
    linarith
  have a1 : 81 * K ≤ K ^ 5 := by
    have := mul_le_mul_of_nonneg_right h4 hK0
    have e : K ^ 4 * K = K ^ 5 := by ring
    linarith
  have a2 : 27 * K ^ 2 ≤ K ^ 5 := by
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg K)
    have e : K ^ 3 * K ^ 2 = K ^ 5 := by ring
    linarith
  have a3 : 9 * K ^ 3 ≤ K ^ 5 := by
    have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hK0 3)
    have e : K ^ 2 * K ^ 3 = K ^ 5 := by ring
    linarith
  exact ⟨h2, h3, a1, by linarith, by linarith, by linarith⟩

/-- Lines and hyperbolas. -/
lemma bound11 (K s : ℝ) (hK : 3 ≤ K) (hs : K ^ 5 < s) :
    (4 * K ^ 2 + 4 * K) * s + 4 * K ^ 2 ≤ (K ^ 4 - 1) * s := by
  obtain ⟨h2, h3, a1, h27, h9, h243⟩ := K_facts K s hK hs
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have ha : 9 * K ^ 2 ≤ K ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg K)
  have hb : 3 * K ≤ K * K := mul_le_mul_of_nonneg_right hK hK0
  have e4 : K ^ 2 * K ^ 2 = K ^ 4 := by ring
  have e2 : K * K = K ^ 2 := by ring
  have c : 1 ≤ K ^ 4 - 4 * K ^ 2 - 4 * K - 1 := by linarith
  have h := mul_le_mul_of_nonneg_right c hs0
  have e : (K ^ 4 - 4 * K ^ 2 - 4 * K - 1) * s =
      (K ^ 4 - 1) * s - (4 * K ^ 2 + 4 * K) * s := by ring
  have hK2 : (0 : ℝ) ≤ K ^ 2 := sq_nonneg K
  linarith

/-- Other curves. -/
lemma boundX (K s P A B : ℝ) (hK : 3 ≤ K) (hs : K ^ 5 < s) (hss : s * s = P)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A + B ≤ K) :
    (K - 1) ^ 2 * (2 * A * B * s + A + B) +
        (K - 1) * Real.sqrt (2 * (P + 1 + 2 * (A - 1) * (B - 1) * s)) + 2 * A * B + 2 ≤
      (K ^ 4 - 1) * s := by
  obtain ⟨h2, h3, a1, h27, h9, h243⟩ := K_facts K s hK hs
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hK2 : (0 : ℝ) ≤ K ^ 2 := sq_nonneg K
  have h4AB : 4 * A * B ≤ K ^ 2 := by
    have q1 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ A + B) hAB
    have q2 := sq_nonneg (A - B)
    nlinarith
  have h4ab : 4 * (A - 1) * (B - 1) ≤ K ^ 2 := by
    have e : 4 * (A - 1) * (B - 1) = 4 * A * B - 4 * A - 4 * B + 4 := by ring
    linarith
  have hsq : Real.sqrt (2 * (P + 1 + 2 * (A - 1) * (B - 1) * s)) ≤ 2 * s := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have t1 : 4 * (A - 1) * (B - 1) * s ≤ K ^ 2 * s := mul_le_mul_of_nonneg_right h4ab hs0
    have t2 : K ^ 2 * s ≤ s * s := mul_le_mul_of_nonneg_right (by linarith) hs0
    have t3 : 243 * s ≤ s * s := mul_le_mul_of_nonneg_right h243.le hs0
    have e1 : 2 * (P + 1 + 2 * (A - 1) * (B - 1) * s) =
        2 * P + 2 + 4 * (A - 1) * (B - 1) * s := by ring
    have e2 : (2 * s) ^ 2 = 4 * (s * s) := by ring
    rw [e1, e2, hss]
    rw [hss] at t2 t3
    linarith
  have e1 : (K - 1) ^ 2 * (2 * A * B * s + A + B) ≤ (K - 1) ^ 2 * (K ^ 2 / 2 * s + K) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have t := mul_le_mul_of_nonneg_right h4AB hs0
    have e : 4 * A * B * s = 2 * (2 * A * B * s) := by ring
    linarith
  have e2 : (K - 1) * Real.sqrt (2 * (P + 1 + 2 * (A - 1) * (B - 1) * s)) ≤
      (K - 1) * (2 * s) := mul_le_mul_of_nonneg_left hsq (by linarith)
  have e3 : 2 * A * B ≤ K ^ 2 / 2 := by linarith
  have fin : (K - 1) ^ 2 * (K ^ 2 / 2 * s + K) + (K - 1) * (2 * s) + K ^ 2 / 2 + 2 ≤
      (K ^ 4 - 1) * s := by
    have h24 : K ^ 2 ≤ K ^ 4 := by
      have := mul_le_mul_of_nonneg_right h2 hK2
      have e : K ^ 2 * K ^ 2 = K ^ 4 := by ring
      linarith
    have p1 : K ^ 2 * s ≤ K ^ 4 * s := mul_le_mul_of_nonneg_right h24 hs0
    have p2 : 9 * (K * s) ≤ K ^ 2 * (K * s) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hK0 hs0)
    have p3 : 0 ≤ K * s := mul_nonneg hK0 hs0
    have p5 : 9 * K ≤ K ^ 2 * K := mul_le_mul_of_nonneg_right h2 hK0
    have e5 : K ^ 2 * K = K ^ 3 := by ring
    have key : (K ^ 4 - 1) * s -
        ((K - 1) ^ 2 * (K ^ 2 / 2 * s + K) + (K - 1) * (2 * s) + K ^ 2 / 2 + 2) =
        (1 / 2) * (K ^ 4 * s - K ^ 2 * s) + (K ^ 2 * (K * s) - 9 * (K * s)) + 7 * (K * s) +
          (s - 9 * K ^ 3) + 8 * K ^ 3 + (3 / 2) * K ^ 2 - K - 2 := by ring
    linarith
  linarith

/-- The final numerical contradiction. -/
lemma final_contra (K s P a b m Fl M : ℝ) (hK : 3 ≤ K) (hs : K ^ 5 < s) (hss : s * s = P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ K) (hm0 : 0 ≤ m) (hm : 2 * m ≤ K)
    (hF0 : 0 ≤ Fl) (hF : Fl ≤ M) (hM : M = (K ^ 4 - 1) * s)
    (hN : P + 1 ≤ 2 * (a + b + 2 * a * b + m * Fl)) : False := by
  obtain ⟨h2, h3, a1, h27, h9, h243⟩ := K_facts K s hK hs
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have h4ab : 4 * a * b ≤ K ^ 2 := by
    have q1 := mul_self_le_mul_self (add_nonneg ha hb) hab
    have q2 := sq_nonneg (a - b)
    nlinarith
  have hM0 : 0 ≤ M := le_trans hF0 hF
  have h1 : 2 * m * Fl ≤ K * M :=
    le_trans (mul_le_mul_of_nonneg_left hF (by linarith))
      (mul_le_mul_of_nonneg_right hm hM0)
  have h5 : K ^ 5 * s < s * s := mul_lt_mul_of_pos_right hs hs0
  have h6 : 0 ≤ K * (s - K - 2) := mul_nonneg hK0 (by linarith)
  have e1 : K * M = K ^ 5 * s - K * s := by rw [hM]; ring
  have e2 : K * (s - K - 2) = K * s - K ^ 2 - 2 * K := by ring
  have e3 : 2 * (a + b + 2 * a * b + m * Fl) = 2 * (a + b) + 4 * a * b + 2 * m * Fl := by ring
  linarith

/-! ## The uniform bound for an absolutely irreducible factor -/

lemma curve_bound (p k e : ℕ) [Fact p.Prime] (hk : 3 ≤ k) (hpe : p = k * e + 1)
    (hp10 : k ^ 10 < p) (hL : LemmaL p k e) (hH : LemmaH p k e) (hX : LemmaX p k e)
    (Γ' : Finset (ZMod p × ZMod p)) (hP' : PropP p e Γ')
    (hnl : ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ¬ ∀ P ∈ Γ', a * P.1 + b * P.2 + c = 0)
    (Θ : (ZMod p)[X][Y]) (hI : AbsIrred Θ) (h1 : 1 ≤ degX Θ) (h2 : 1 ≤ Θ.natDegree)
    (hk' : degX Θ + Θ.natDegree ≤ k) :
    ((zerosOn Γ' Θ).card : ℝ) ≤ ((k : ℝ) ^ 4 - 1) * Real.sqrt p := by
  obtain ⟨hK, hs5, hss⟩ := real_setup hk hp10
  obtain ⟨hK2, hK3, a1, h27, h9, h243⟩ := K_facts (k : ℝ) (Real.sqrt p) hK hs5
  have hk2 : 2 ≤ k := by omega
  have hs0 : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hb11 := bound11 (k : ℝ) (Real.sqrt p) hK hs5
  by_cases h11 : degX Θ = 1 ∧ Θ.natDegree = 1
  · rcases bideg11_cases Θ hI h11.1 h11.2 with ⟨a, b, c, hab, hz⟩ | ⟨x₀, y₀, D, hD, hz⟩
    · rcases hL hk2 hpe Γ' hP' a b c hab with hall | hlt
      · exact absurd hall (hnl a b c hab)
      · have hlt' : ((zerosOn Γ' Θ).card : ℝ) <
            2 * (k : ℝ) ^ 2 * Real.sqrt p + 4 * (k : ℝ) ^ 2 := by
          unfold zerosOn
          convert @lt_of_filter_iff _ Γ' _ _ _ _ (fun P _ => hz P.1 P.2) _ hlt
        have t : 0 ≤ (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) * Real.sqrt p :=
          mul_nonneg (by nlinarith) hs0
        have e : (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)) * Real.sqrt p =
            (4 * (k : ℝ) ^ 2 + 4 * k) * Real.sqrt p - 2 * (k : ℝ) ^ 2 * Real.sqrt p := by ring
        linarith
    · have hlt := hH hk2 hpe Γ' hP' x₀ y₀ D hD
      have hlt' : ((zerosOn Γ' Θ).card : ℝ) <
          (4 * (k : ℝ) ^ 2 + 4 * k) * Real.sqrt p := by
        unfold zerosOn
        convert @lt_of_filter_iff _ Γ' _ _ _ _ (fun P _ => hz P.1 P.2) _ hlt
      have t : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
      linarith
  · have hkp : k < p := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) k) hp10
    have hXb := hX hk2 hpe Γ' hP' Θ hI h1 h2 h11 (by omega) (by omega)
    have A1 : (1 : ℝ) ≤ (degX Θ : ℝ) := by exact_mod_cast h1
    have B1 : (1 : ℝ) ≤ (Θ.natDegree : ℝ) := by exact_mod_cast h2
    have AB : (degX Θ : ℝ) + (Θ.natDegree : ℝ) ≤ k := by exact_mod_cast hk'
    have hbX := boundX (k : ℝ) (Real.sqrt p) (p : ℝ) (degX Θ) (Θ.natDegree) hK hs5 hss A1 B1 AB
    linarith

end

end Fin
end IndexK
