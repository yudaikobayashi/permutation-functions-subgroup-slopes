/-
Lemma 12 (hyperbolas), part 4: the real inequalities at the end of the proof.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemH

/-! ### Real inequalities -/

lemma le_of_scaled {k ki U V : ℝ} (hki : k * ki = 1) (hki0 : 0 ≤ ki) (h : U ≤ k * V) :
    U * ki ≤ V := by
  calc U * ki ≤ (k * V) * ki := mul_le_mul_of_nonneg_right h hki0
    _ = V := by linear_combination V * hki

lemma ge_of_scaled {k ki U V : ℝ} (hki : k * ki = 1) (hki0 : 0 ≤ ki) (h : k * V ≤ U) :
    V ≤ U * ki := by
  calc V = (k * V) * ki := by linear_combination -V * hki
    _ ≤ U * ki := mul_le_mul_of_nonneg_right h hki0

lemma side_arith (k s p ki : ℝ) (hk : 2 ≤ k) (hs : 4 * k ^ 2 + 4 * k < s) (hp : s * s = p)
    (hki : k * ki = 1) (hki0 : 0 ≤ ki) :
    0 ≤ (p - 3 - 2 * k * s) * ki ∧
      (p + 4 * k ^ 2 * s) * ki ^ 2 ≤ (p + 1 + 2 * k * s) * ki := by
  have hs0 : 0 < s := by nlinarith [sq_nonneg k]
  have hp0 : 0 ≤ p := by rw [← hp]; exact mul_nonneg hs0.le hs0.le
  have hkk : 0 ≤ k * (k - 2) := mul_nonneg (by linarith) (by linarith)
  constructor
  · apply mul_nonneg _ hki0
    have h1 : 0 ≤ s - (2 * k + 3) := by nlinarith
    nlinarith [mul_nonneg hs0.le h1]
  · have h2 : (p + 4 * k ^ 2 * s) * ki ≤ p + 1 + 2 * k * s := by
      apply le_of_scaled hki hki0
      have h3 : 0 ≤ s - 2 * k ^ 2 := by nlinarith [sq_nonneg k]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ k - 2 by linarith) hp0, mul_nonneg hs0.le h3]
    calc (p + 4 * k ^ 2 * s) * ki ^ 2 = ((p + 4 * k ^ 2 * s) * ki) * ki := by ring
      _ ≤ (p + 1 + 2 * k * s) * ki := mul_le_mul_of_nonneg_right h2 hki0

lemma final_arith (k s p ki n j : ℝ) (hk : 2 ≤ k) (hs : 4 * k ^ 2 + 4 * k < s) (hp : s * s = p)
    (hki : k * ki = 1) (hn : 0 ≤ n) (hnj : n + j ≤ p)
    (H : ((p - 3 - 2 * k * s) * ki) ^ 2 ≤
      2 * ((p + 1 + 2 * k * s) * ki) + (j - 2) * ((p + 4 * k ^ 2 * s) * ki ^ 2)) :
    n < (4 * k ^ 2 + 4 * k) * s := by
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := by nlinarith [sq_nonneg k]
  have hp0 : 0 < p := by rw [← hp]; exact mul_pos hs0 hs0
  have e1 : k ^ 2 * ((p - 3 - 2 * k * s) * ki) ^ 2 = (p - 3 - 2 * k * s) ^ 2 := by
    linear_combination ((p - 3 - 2 * k * s) ^ 2 * (k * ki + 1)) * hki
  have e2 : k ^ 2 * (2 * ((p + 1 + 2 * k * s) * ki) + (j - 2) * ((p + 4 * k ^ 2 * s) * ki ^ 2)) =
      2 * k * (p + 1 + 2 * k * s) + (j - 2) * (p + 4 * k ^ 2 * s) := by
    linear_combination
      (2 * k * (p + 1 + 2 * k * s) + (j - 2) * (p + 4 * k ^ 2 * s) * (k * ki + 1)) * hki
  have H' : (p - 3 - 2 * k * s) ^ 2 ≤
      2 * k * (p + 1 + 2 * k * s) + (j - 2) * (p + 4 * k ^ 2 * s) := by
    have h := mul_le_mul_of_nonneg_left H (sq_nonneg k)
    rw [e1, e2] at h
    exact h
  have hks : 0 < k ^ 2 * s := mul_pos (pow_pos hk0 2) hs0
  have hC : 0 ≤ p + 4 * k ^ 2 * s := by linarith
  have h1 : (j - 2) * (p + 4 * k ^ 2 * s) ≤ (p - n - 2) * (p + 4 * k ^ 2 * s) :=
    mul_le_mul_of_nonneg_right (by linarith) hC
  have h2 : n * (p + 4 * k ^ 2 * s) ≤ 4 * k ^ 2 * s * p + 4 * k * s * p +
      (2 * k + 4 - 4 * k ^ 2) * p + 2 * k - 9 - 4 * k ^ 2 * s - 12 * k * s := by
    nlinarith [H', h1]
  have h3 : n * p ≤ n * (p + 4 * k ^ 2 * s) := by
    nlinarith [mul_nonneg hn hks.le]
  have hkk : 0 ≤ k * (k - 2) := mul_nonneg (by linarith) (by linarith)
  have h4 : (2 * k + 4 - 4 * k ^ 2) * p ≤ 0 := by
    have h5 : 0 ≤ (4 * k ^ 2 - 2 * k - 4) * p := mul_nonneg (by nlinarith) hp0.le
    linarith
  have h5 : 2 * k - 9 - 4 * k ^ 2 * s - 12 * k * s < 0 := by
    have h6 : 0 < k * s := mul_pos hk0 hs0
    have h7 : k ≤ k * s := by nlinarith
    nlinarith
  have h6 : n * p < (4 * k ^ 2 + 4 * k) * s * p := by nlinarith
  exact lt_of_mul_lt_mul_right h6 hp0.le

end LemH
end IndexK
