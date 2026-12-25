/-
Proof of Theorem 1 of the paper from Proposition 17 (`PropS`), Lemmas 10, 12, 13
(`LemmaL`, `LemmaH`, `LemmaX`) and the reduction to absolutely irreducible factors
(`LemmaFactor`).  This is §6 of the paper.
-/
import IndexK.Final.Part2

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Fin

noncomputable section

theorem theorem1_of_lemmas (p k : ℕ) [Fact p.Prime]
    (hS : ∀ e, PropS p k e) (hL : ∀ e, LemmaL p k e) (hH : ∀ e, LemmaH p k e)
    (hX : ∀ e, LemmaX p k e) (hFac : LemmaFactor p) : Theorem1 p k := by
  intro hk hdvd hp10 f hf
  by_contra hna
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hke : k * ((p - 1) / k) = p - 1 := Nat.mul_div_cancel' hdvd
  generalize (p - 1) / k = e at hf hke
  have hpe : p = k * e + 1 := by omega
  -- `e ≥ 4k(k-1)`
  have he : 4 * k * (k - 1) ≤ e := by
    have h10 : k ^ 10 = k * k ^ 9 := by ring
    have h2 : k ^ 9 ≤ e := by
      have h3 : k * k ^ 9 ≤ k * e := by omega
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have h7 : 4 ≤ k ^ 7 := by
      have h8 := Nat.pow_le_pow_left hk 7
      have h9 : 4 ≤ 3 ^ 7 := by norm_num
      exact h9.trans h8
    have h9 : k ^ 9 = k * k * k ^ 7 := by ring
    have h4 : 4 * k * (k - 1) ≤ 4 * k * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h5 : k * k * 4 ≤ k * k * k ^ 7 := Nat.mul_le_mul_left _ h7
    have h6 : 4 * k * k = k * k * 4 := by ring
    rw [← h9] at h5
    exact (h4.trans (h6.le.trans h5)).trans h2
  -- the graph has property (P)
  have hP : PropP p e (graph f) := graph_propP e f hf
  obtain ⟨Γ', hΓ', Ψ, hprim, hα, hβ, hαβ, hbig⟩ := hS e hk hpe he _ hP
  have hP' : PropP p e Γ' := by
    rcases hΓ' with rfl | rfl
    · exact hP
    · exact swap_propP hP
  have hnl : ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ¬ ∀ P ∈ Γ', a * P.1 + b * P.2 + c = 0 :=
    fun a b c hab => not_line hna hΓ' a b c hab
  obtain ⟨T, hT, hTa, hTb, hcard⟩ := hFac Ψ hprim.ne_zero Γ' hP'.x_inj hP'.y_inj
  obtain ⟨hK, hs5, hss⟩ := real_setup hk hp10
  have hbound : ∀ Θ ∈ T, (zerosOn Γ' Θ).card ≤ ⌊((k : ℝ) ^ 4 - 1) * Real.sqrt p⌋₊ := by
    intro Θ hΘ
    obtain ⟨hI, h1, h2⟩ := hT Θ hΘ
    have ha := list_le_sum degX T Θ hΘ
    have hb := list_le_sum Polynomial.natDegree T Θ hΘ
    exact Nat.le_floor (curve_bound p k e hk hpe hp10 (hL e) (hH e) (hX e) Γ' hP' hnl Θ hI
      h1 h2 (by omega))
  have hsum := list_sum_le (fun Θ => (zerosOn Γ' Θ).card) _ T hbound
  have hlenA := list_length_le degX T (fun Θ h => (hT Θ h).2.1)
  have hlenB := list_length_le Polynomial.natDegree T (fun Θ h => (hT Θ h).2.2)
  have hN : p + 1 ≤ 2 * (zerosOn Γ' Ψ).card :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hbig)
  have hNat : p + 1 ≤ 2 * (degX Ψ + Ψ.natDegree + 2 * degX Ψ * Ψ.natDegree +
      T.length * ⌊((k : ℝ) ^ 4 - 1) * Real.sqrt p⌋₊) := by
    have := hcard.trans (Nat.add_le_add_left hsum _)
    omega
  have hlen : 2 * T.length ≤ k := by omega
  have hK4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 - 1 := by
    have := (K_facts (k : ℝ) (Real.sqrt p) hK hs5).1
    nlinarith
  have hM0 : (0 : ℝ) ≤ ((k : ℝ) ^ 4 - 1) * Real.sqrt p := mul_nonneg hK4 (Real.sqrt_nonneg _)
  have hF := Nat.floor_le hM0
  have hNatR : (p : ℝ) + 1 ≤ 2 * ((degX Ψ : ℝ) + (Ψ.natDegree : ℝ) +
      2 * (degX Ψ : ℝ) * (Ψ.natDegree : ℝ) +
      (T.length : ℝ) * (⌊((k : ℝ) ^ 4 - 1) * Real.sqrt p⌋₊ : ℝ)) := by
    exact_mod_cast hNat
  have hαβR : (degX Ψ : ℝ) + (Ψ.natDegree : ℝ) ≤ k := by exact_mod_cast hαβ
  have hmR : 2 * (T.length : ℝ) ≤ k := by exact_mod_cast hlen
  exact final_contra (k : ℝ) (Real.sqrt p) (p : ℝ) (degX Ψ) (Ψ.natDegree) (T.length)
    (⌊((k : ℝ) ^ 4 - 1) * Real.sqrt p⌋₊ : ℝ) _ hK hs5 hss (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hαβR (Nat.cast_nonneg _) hmR (Nat.cast_nonneg _) hF rfl hNatR

end

end Fin
end IndexK

#print axioms IndexK.Fin.theorem1_of_lemmas
