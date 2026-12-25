/-
The numerical inequalities for the curve bound from point counts.  Mathlib only.
-/
import Mathlib

namespace IndexK

namespace LXC

/-- The leading coefficient is small enough for every admissible bidegree:
`2αβ(k+1)² + (2k²-4k-6)(α+β) + 8 + k + 2 ≤ k⁴`. -/
theorem shape_bound (k α β : ℕ) (hk : 3 ≤ k) (hα : 2 ≤ α) (hβ : 1 ≤ β) (hαβ : α + β ≤ k) :
    2 * (α : ℝ) * β * ((k : ℝ) + 1) ^ 2 + (2 * (k : ℝ) ^ 2 - 4 * k - 6) * ((α : ℝ) + β) + 8 +
      k + 2 ≤ (k : ℝ) ^ 4 := by
  rcases Nat.lt_or_ge k 5 with h5 | h5
  · have hc : (k = 3 ∧ α = 2 ∧ β = 1) ∨ (k = 4 ∧ α = 2 ∧ β = 1) ∨ (k = 4 ∧ α = 2 ∧ β = 2) ∨
        (k = 4 ∧ α = 3 ∧ β = 1) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num
  · have hK : (5 : ℝ) ≤ k := by exact_mod_cast h5
    have ha : (0 : ℝ) ≤ α := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ β := Nat.cast_nonneg _
    have hab : (α : ℝ) + β ≤ k := by exact_mod_cast hαβ
    generalize (k : ℝ) = K at hK hab ⊢
    generalize (α : ℝ) = a at ha hab ⊢
    generalize (β : ℝ) = b at hb hab ⊢
    have h1 : 4 * a * b ≤ K ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg (K - (a + b))]
    have hc0 : 0 ≤ 2 * K ^ 2 - 4 * K - 6 := by nlinarith
    have h2 : (2 * K ^ 2 - 4 * K - 6) * (a + b) ≤ (2 * K ^ 2 - 4 * K - 6) * K :=
      mul_le_mul_of_nonneg_left hab hc0
    have h3 : 4 * a * b * ((K + 1) ^ 2) ≤ K ^ 2 * ((K + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h4 : 0 ≤ K ^ 2 * ((K - 5) * (K - 1)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    nlinarith [h2, h3, h4]

/-- The final real inequality. -/
theorem num_bound (K s Pp a b E0 E1 E2 : ℝ) (hK : 3 ≤ K) (hs : K ^ 5 < s) (hss : s * s = Pp)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ K)
    (hL : 2 * a * b * (K + 1) ^ 2 + (2 * K ^ 2 - 4 * K - 6) * (a + b) + 8 + K + 2 ≤ K ^ 4)
    (hE0 : E0 = 2 * (a - 1) * (b - 1) * s)
    (hE1 : E1 = (2 * K * a * b - 2 * (a + b) + 2) * s + 2 * K * (a + b))
    (hE2 : E2 = (2 * K ^ 2 * a * b + (2 * K ^ 2 - 4 * K) * (a + b) + 2) * s +
      3 * K ^ 2 * (a + b)) :
    (E2 + 2 * E1 + E0) + Real.sqrt (2 * K * (Pp + 1 + E1)) + 2 * a * b ≤ (K ^ 4 - 1) * s := by
  have hK2 : 9 ≤ K ^ 2 := by nlinarith
  have hK3 : 27 ≤ K ^ 3 := by nlinarith
  have hK5 : K ^ 5 = K ^ 3 * K ^ 2 := by ring
  have f0 : 0 ≤ K ^ 2 * (K ^ 3 - 3 * K - 5) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have f1 : 3 * K ^ 3 + 5 * K ^ 2 ≤ K ^ 5 := by nlinarith
  have hs0 : 0 ≤ s := by nlinarith
  have h4 : 4 * a * b ≤ K ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg (K - (a + b))]
  have hab0 : 0 ≤ a + b := by linarith
  -- the additive terms
  have hadd : (3 * K ^ 2 + 4 * K) * (a + b) + 2 * a * b ≤ s := by
    have t1 : (3 * K ^ 2 + 4 * K) * (a + b) ≤ (3 * K ^ 2 + 4 * K) * K :=
      mul_le_mul_of_nonneg_left hab (by nlinarith)
    nlinarith
  -- the identity for the sum of the error terms
  have hid : E2 + 2 * E1 + E0 =
      (2 * a * b * (K + 1) ^ 2 + (2 * K ^ 2 - 4 * K - 6) * (a + b) + 8) * s +
        (3 * K ^ 2 + 4 * K) * (a + b) := by
    rw [hE0, hE1, hE2]; ring
  have hLs : (2 * a * b * (K + 1) ^ 2 + (2 * K ^ 2 - 4 * K - 6) * (a + b) + 8 + K) * s ≤
      (K ^ 4 - 2) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
  -- the square root
  have hE1le : E1 ≤ (K ^ 3 / 2 + 2) * s + 2 * K ^ 2 := by
    rw [hE1]
    have t1 : 2 * K * a * b ≤ K ^ 3 / 2 := by nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ K)]
    have t2 : (2 * K * a * b - 2 * (a + b) + 2) * s ≤ (K ^ 3 / 2 + 2) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs0
    have t3 : 2 * K * (a + b) ≤ 2 * K * K := mul_le_mul_of_nonneg_left hab (by linarith)
    nlinarith
  have hE1s : 2 + 2 * E1 ≤ s * s := by
    have t1 : (K ^ 3 + 5) * s ≤ s * s := by
      have : K ^ 3 + 5 ≤ s := by nlinarith
      nlinarith
    have t2 : 4 * K ^ 2 + 2 ≤ s := by nlinarith
    nlinarith
  have hsq : Real.sqrt (2 * K * (Pp + 1 + E1)) ≤ K * s := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by linarith) hs0, ?_⟩
    rw [← hss]
    have t1 : 2 * (s * s + 1 + E1) ≤ 3 * (s * s) := by linarith
    have t2 : 2 * K * (s * s + 1 + E1) ≤ K * (3 * (s * s)) := by
      have := mul_le_mul_of_nonneg_left t1 (by linarith : (0:ℝ) ≤ K)
      linarith
    have t3 : K * (3 * (s * s)) ≤ K * (K * (s * s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (mul_self_nonneg s))
        (by linarith)
    calc 2 * K * (s * s + 1 + E1) ≤ K * (3 * (s * s)) := t2
      _ ≤ K * (K * (s * s)) := t3
      _ = (K * s) ^ 2 := by ring
  rw [hid]
  nlinarith [hLs, hadd, hsq]

end LXC

end IndexK
