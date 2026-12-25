/-
Lemma 13 (other curves) of the paper: `lemmaX`.

Parts:
* `IndexK/LemmaX/Part1.lean`: exchange of the two variables;
* `IndexK/LemmaX/Part2.lean`: all but `2αβ` points of `Γ ∩ Z(Ψ)` are good (uses Lemma 7);
* `IndexK/LemmaX/Part3.lean`: characters with `χ^k = 1`, the bilinear bound for the matrix `M`;
* `IndexK/LemmaX/Part5.lean`: the case `deg_x Ψ ≥ 2`.
-/
import IndexK.LemmaX.Part5

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

open LX in
/-- Lemma 13 (other curves), from the external result `CurveWeil` and Lemma 7 over the
algebraic closure. -/
theorem lemmaX (p k e : ℕ) [Fact p.Prime] (CW : CurveWeil p)
    (hRes : LemmaRes (AlgebraicClosure (ZMod p))) : LemmaX p k e := by
  intro hk hp Γ hΓ Ψ hΨ hα hβ hne hαp hβp
  by_cases h2 : 2 ≤ degX Ψ
  · exact main_case p k e CW hRes hk hp Γ hΓ Ψ hΨ h2 hβ hαp hβp
  · have hβ2 : 2 ≤ Ψ.natDegree := by
      by_contra h
      exact hne ⟨by omega, by omega⟩
    have e1 : (Bivariate.swap Ψ).natDegree = degX Ψ := rfl
    have h := main_case p k e CW hRes hk hp (swapSet Γ) (propP_swapSet hΓ) (Bivariate.swap Ψ)
      (absIrred_swap hΨ) (by rw [degX_swap]; exact hβ2) (by rw [e1]; exact hα)
      (by rw [degX_swap]; exact hβp) (by rw [e1]; exact hαp)
    rw [zerosOn_swap, card_swapSet, degX_swap, e1] at h
    have e2 : 2 * ((Ψ.natDegree : ℝ) - 1) * ((degX Ψ : ℝ) - 1) * Real.sqrt p =
        2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p := by ring
    rw [e2] at h
    refine le_trans h (le_of_eq ?_)
    ring

end IndexK

#print axioms IndexK.lemmaX
