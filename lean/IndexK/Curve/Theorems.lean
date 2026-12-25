/-
Theorem 1 and Theorem 3 of the paper with no hypothesis.

`IndexK/Final.lean` proves Theorem 1 from the lemmas of the paper, among them Lemma 13
(`LemmaX`), which depends on the hypothesis `CurveWeil p`.  Lemma 13 is used in one place only:
the last case of `Fin.curve_bound` (`IndexK/Final/Part2.lean`).  Here that case is replaced by
`IndexK.curveBoundX` (`IndexK/Curve/Main.lean`), which has no hypothesis.  The two declarations
`curve_bound'` and `theorem1_of_lemmas'` are copies of `Fin.curve_bound` and
`Fin.theorem1_of_lemmas` with this single change.
-/
import IndexK.Curve.Main
import IndexK.Main
import IndexK.Index4.Main
import IndexK.Weil.Plane

open Polynomial Polynomial.Bivariate Configuration Projectivization

open scoped Classical LinearAlgebra.Projectivization

namespace IndexK
namespace Fin

noncomputable section

lemma curve_bound' (p k e : ℕ) [Fact p.Prime] (hk : 3 ≤ k) (hpe : p = k * e + 1)
    (hp10 : k ^ 10 < p) (hL : LemmaL p k e) (hH : LemmaH p k e) (hXb : CurveBoundX p k)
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
  · exact hXb hk hp10 e hpe Γ' hP' Θ hI h1 h2 h11 hk'

theorem theorem1_of_lemmas' (p k : ℕ) [Fact p.Prime]
    (hS : ∀ e, PropS p k e) (hL : ∀ e, LemmaL p k e) (hH : ∀ e, LemmaH p k e)
    (hXb : CurveBoundX p k) (hFac : LemmaFactor p) : Theorem1 p k := by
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
    exact Nat.le_floor (curve_bound' p k e hk hpe hp10 (hL e) (hH e) hXb Γ' hP' hnl Θ hI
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

/-- **Theorem 1**, no hypothesis.  Let `k ≥ 3`, `p ≡ 1 (mod k)` prime, `p > k^10`.  If
`f - c·id` is a permutation of `F_p` for `c = 0` and every `c` with `c^((p-1)/k) = 1`, then `f`
is affine. -/
theorem theorem1_unconditional (p k : ℕ) [Fact p.Prime] : Theorem1 p k :=
  Fin.theorem1_of_lemmas' p k
    (fun e => PS.propS p k e (Sq.lemmaDual p k e) (IncP.lemmaInc (ZMod p))
      (St.lemmaStruct (ZMod p) (IncP.lemmaInc (ZMod p))))
    (fun e => lemmaL p k e (LW.lemmaW p (Weil.weilPoly p)))
    (fun e => lemmaH p k e (LW.lemmaW p (Weil.weilPoly p)))
    (curveBoundX p k)
    (Fac.lemmaFactor p (ResP.lemmaRes _))

/-- Theorem 3 as a statement on functions, all `k`; no hypothesis. -/
theorem theorem3Fun_unconditional (p k : ℕ) [Fact p.Prime] : Theorem3Fun p k :=
  Plane.theorem3Fun p k (propK2 p) (propK3 p) (theorem2 p) (theorem1_unconditional p k)

/-- **Theorem 3** (`thm:plane`), all cases (`k ≤ 4` or `p > k^10`); no hypothesis. -/
theorem theorem3_unconditional {P L : Type*} [Membership P L] [ProjectivePlane P L] [Finite P]
    [Finite L] (p : ℕ) [Fact p.Prime]
    (hp : ProjectivePlane.order P L = p) (P₀ : P) (ℓ B : L)
    (hP : P₀ ∈ ℓ) (hT : Nat.card (Plane.centralCollineations P₀ ℓ) = p) (hB : P₀ ∉ B)
    (H : Subgroup (Equiv.Perm P × Equiv.Perm L)) (hH : H ≤ Plane.centralCollineations P₀ B)
    (hk : (p - 1) / Nat.card H ≤ 4 ∨ ((p - 1) / Nat.card H) ^ 10 < p) :
    ∃ (π : P ≃ ℙ (ZMod p) (Fin 3 → ZMod p)) (Λ : L ≃ ℙ (ZMod p) (Fin 3 → ZMod p)),
      ∀ S m, π S ∈ Λ m ↔ S ∈ m :=
  Plane.theorem3 p (propK2 p) (propK3 p) (theorem2 p) hp P₀ ℓ B hP hT hB H hH
    (theorem1_unconditional p _) hk

#print axioms theorem1_unconditional
#print axioms theorem3Fun_unconditional
#print axioms theorem3_unconditional

end IndexK
