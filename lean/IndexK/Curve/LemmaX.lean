/-
The curve bound used in the proof of Theorem 1 (`CurveBoundX`), from the point counts on the
Kummer covers (`CurveCount`).  This replaces Lemma 13 (`LemmaX`, from `CurveWeil`) in the
proof of Theorem 1.
-/
import IndexK.Curve.LemmaX.Core
import IndexK.Curve.LemmaX.Num
import IndexK.Res

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

noncomputable section

namespace LXC

open LX

/-- The case `deg_x Θ ≥ 2`. -/
theorem bound_of_two_le (p k : ℕ) [Fact p.Prime] (hC : CurveCount p k) (hk : 3 ≤ k)
    (hp10 : k ^ 10 < p) (e : ℕ) (hpe : p = k * e + 1)
    (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ)
    (Θ : (ZMod p)[X][Y]) (hI : AbsIrred Θ) (hα : 2 ≤ degX Θ) (hβ : 1 ≤ Θ.natDegree)
    (hk' : degX Θ + Θ.natDegree ≤ k) :
    ((zerosOn Γ Θ).card : ℝ) ≤ ((k : ℝ) ^ 4 - 1) * Real.sqrt p := by
  have hkp : k < p := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) k) hp10
  have hdvd : k ∣ p - 1 := ⟨e, by omega⟩
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hs5 : (k : ℝ) ^ 5 < Real.sqrt p := by
    rw [Real.lt_sqrt (by positivity)]
    have : ((k ^ 10 : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hp10
    calc ((k : ℝ) ^ 5) ^ 2 = ((k ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ < p := this
  have hss : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have ha1 : (1 : ℝ) ≤ (degX Θ : ℝ) := by exact_mod_cast (by omega : 1 ≤ degX Θ)
  have hb1 : (1 : ℝ) ≤ (Θ.natDegree : ℝ) := by exact_mod_cast hβ
  have hab : (degX Θ : ℝ) + (Θ.natDegree : ℝ) ≤ k := by exact_mod_cast hk'
  obtain ⟨𝒬, inst, pt, hcard, huniq, h1, h2⟩ := hC (by omega) hdvd Θ hI hα hβ
  have hprod0 : 0 ≤ ((degX Θ : ℝ) - 1) * ((Θ.natDegree : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hE1 : 0 ≤ errOne k (degX Θ) Θ.natDegree (Real.sqrt p) := by
    unfold errOne
    have t1 : 0 ≤ 2 * (k : ℝ) * (degX Θ : ℝ) * (Θ.natDegree : ℝ) -
        2 * ((degX Θ : ℝ) + (Θ.natDegree : ℝ)) + 2 := by
      have : (degX Θ : ℝ) * (Θ.natDegree : ℝ) ≤ (k : ℝ) * ((degX Θ : ℝ) * (Θ.natDegree : ℝ)) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith
    have t2 : 0 ≤ 2 * (k : ℝ) * ((degX Θ : ℝ) + (Θ.natDegree : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg t1 hs0
    linarith
  have hE2 : 0 ≤ errTwo k (degX Θ) Θ.natDegree (Real.sqrt p) := by
    unfold errTwo
    have c1 : 0 ≤ 2 * (k : ℝ) ^ 2 - 4 * k := by nlinarith
    have t1 : 0 ≤ 2 * (k : ℝ) ^ 2 * (degX Θ : ℝ) * (Θ.natDegree : ℝ) +
        (2 * (k : ℝ) ^ 2 - 4 * k) * ((degX Θ : ℝ) + (Θ.natDegree : ℝ)) + 2 := by
      have u1 : 0 ≤ 2 * (k : ℝ) ^ 2 * (degX Θ : ℝ) * (Θ.natDegree : ℝ) := by positivity
      have u2 : 0 ≤ (2 * (k : ℝ) ^ 2 - 4 * k) * ((degX Θ : ℝ) + (Θ.natDegree : ℝ)) :=
        mul_nonneg c1 (by linarith)
      linarith
    have t2 : 0 ≤ 3 * (k : ℝ) ^ 2 * ((degX Θ : ℝ) + (Θ.natDegree : ℝ)) := by positivity
    have := mul_nonneg t1 hs0
    linarith
  have hNp : (p : ℝ) + 1 ≤ (p : ℝ) + 1 +
      2 * ((degX Θ : ℝ) - 1) * ((Θ.natDegree : ℝ) - 1) * Real.sqrt p := by
    have : 0 ≤ 2 * (((degX Θ : ℝ) - 1) * ((Θ.natDegree : ℝ) - 1)) * Real.sqrt p :=
      mul_nonneg (by linarith) hs0
    linarith
  have hcore := @main_core2 p k e _ (ResP.lemmaRes _) (by omega) hpe Γ hΓ Θ hI hα (by omega)
    𝒬 inst pt _ _ _ hE1 hE2 hNp hcard huniq h1 h2
  have hnum := num_bound (k : ℝ) (Real.sqrt p) (p : ℝ) (degX Θ) (Θ.natDegree)
    (2 * ((degX Θ : ℝ) - 1) * ((Θ.natDegree : ℝ) - 1) * Real.sqrt p)
    (errOne k (degX Θ) Θ.natDegree (Real.sqrt p)) (errTwo k (degX Θ) Θ.natDegree (Real.sqrt p))
    hK hs5 hss ha1 hb1 hab (shape_bound k (degX Θ) Θ.natDegree hk hα hβ hk') rfl rfl rfl
  have e0 : (p : ℝ) + 1 + 2 * ((degX Θ : ℝ) - 1) * ((Θ.natDegree : ℝ) - 1) * Real.sqrt p -
      ((p : ℝ) + 1) = 2 * ((degX Θ : ℝ) - 1) * ((Θ.natDegree : ℝ) - 1) * Real.sqrt p := by ring
  rw [e0] at hcore
  exact hcore.trans hnum

end LXC

open LX LXC in
/-- **The curve bound of the proof of Theorem 1 from point counts on Kummer covers.** -/
theorem curveBoundX_of_count (p k : ℕ) [Fact p.Prime] (hC : CurveCount p k) :
    CurveBoundX p k := by
  intro hk hp10 e hpe Γ hΓ Θ hI h1 h2 h11 hk'
  by_cases h : 2 ≤ degX Θ
  · exact bound_of_two_le p k hC hk hp10 e hpe Γ hΓ Θ hI h h2 hk'
  · have hβ2 : 2 ≤ Θ.natDegree := by
      by_contra h'
      exact h11 ⟨by omega, by omega⟩
    have e1 : (Bivariate.swap Θ).natDegree = degX Θ := rfl
    have hb := bound_of_two_le p k hC hk hp10 e hpe (swapSet Γ) (propP_swapSet hΓ)
      (Bivariate.swap Θ) (absIrred_swap hI) (by rw [degX_swap]; exact hβ2)
      (by rw [e1]; exact h1) (by rw [degX_swap, e1]; omega)
    rwa [zerosOn_swap, card_swapSet] at hb
end

end IndexK

#print axioms IndexK.curveBoundX_of_count
