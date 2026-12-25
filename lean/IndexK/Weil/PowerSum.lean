/-
Bounded power sums: if `|∑ ω^n| ≤ C r^n` for all `n ≥ 1`, then `|ω| ≤ r` for every `ω`.

Proof.  Fix `w0 ∈ ω` and let `P = ∏_{v ≠ w0} (X - v)` over the distinct elements of `ω`.
Then `∑_k P_k p_{N+k} = c(w0) w0^N P(w0)` with `P(w0) ≠ 0`, so
`(|w0|/r)^N |P(w0)| ≤ C ∑_k |P_k| r^k` for all `N ≥ 1`, which forces `|w0| ≤ r`.
-/
import IndexK.Weil.Defs

open Polynomial

namespace IndexK
namespace Weil

theorem powerSumBound : PowerSumBound := by
  intro ω C r hr h w0 hw0
  by_contra hlt
  push_neg at hlt
  classical
  set P : ℂ[X] := ∏ v ∈ ω.toFinset.erase w0, (X - Polynomial.C v) with hP
  have hPw0 : P.eval w0 ≠ 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro v hv
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hv).symm
  have key : ∀ N : ℕ, (ω.count w0 : ℂ) * w0 ^ N * P.eval w0 =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (ω.map (fun w => w ^ (N + k))).sum := by
    intro N
    have h1 : ∀ k, (ω.map (fun w => w ^ (N + k))).sum =
        ∑ w ∈ ω.toFinset, (ω.count w : ℂ) * w ^ (N + k) := by
      intro k
      rw [Finset.sum_multiset_map_count]
      simp [nsmul_eq_mul]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ w ∈ ω.toFinset, ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * ((ω.count w : ℂ) * w ^ (N + k)) = (ω.count w : ℂ) * w ^ N * P.eval w := by
      intro w _
      rw [eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [Finset.sum_congr rfl h2]
    symm
    apply Finset.sum_eq_single w0
    · intro v hv hne
      have hz : P.eval v = 0 := by
        rw [hP, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hv⟩) (by simp)
      rw [hz, mul_zero]
    · intro hn
      exact absurd (Multiset.mem_toFinset.mpr hw0) hn
  set B : ℝ := C * ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * r ^ k with hB
  set c : ℝ := ‖P.eval w0‖ with hc
  have hcpos : 0 < c := norm_pos_iff.mpr hPw0
  have hcount : (1 : ℝ) ≤ (ω.count w0 : ℝ) := by
    exact_mod_cast Multiset.count_pos.mpr hw0
  have bound : ∀ N : ℕ, 1 ≤ N → (‖w0‖ / r) ^ N * c ≤ B := by
    intro N hN
    have e1 : ‖(ω.count w0 : ℂ) * w0 ^ N * P.eval w0‖ = (ω.count w0 : ℝ) * ‖w0‖ ^ N * c := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have e2 : ‖∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (ω.map (fun w => w ^ (N + k))).sum‖ ≤ r ^ N * B := by
      refine (norm_sum_le _ _).trans ?_
      rw [hB, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      have h3 := h (N + k) (by omega)
      calc ‖P.coeff k‖ * ‖(ω.map (fun w => w ^ (N + k))).sum‖
          ≤ ‖P.coeff k‖ * (C * r ^ (N + k)) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = C * (r ^ N * (‖P.coeff k‖ * r ^ k)) := by ring
    have e3 : (ω.count w0 : ℝ) * ‖w0‖ ^ N * c ≤ r ^ N * B := by
      rw [← e1, key N]; exact e2
    have e4 : ‖w0‖ ^ N * c ≤ r ^ N * B := by
      refine le_trans ?_ e3
      have : 0 ≤ ‖w0‖ ^ N * c := by positivity
      nlinarith
    have hrN : 0 < r ^ N := pow_pos hr N
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hrN]
    linarith
  have hy : 1 < ‖w0‖ / r := by
    rw [one_lt_div hr]; exact hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / c) hy
  have h5 : (‖w0‖ / r) ^ n ≤ (‖w0‖ / r) ^ (n + 1) :=
    pow_le_pow_right₀ hy.le (Nat.le_succ n)
  have h6 := bound (n + 1) (by omega)
  rw [div_lt_iff₀ hcpos] at hn
  have : (‖w0‖ / r) ^ n * c ≤ (‖w0‖ / r) ^ (n + 1) * c :=
    mul_le_mul_of_nonneg_right h5 hcpos.le
  linarith

end Weil
end IndexK

#print axioms IndexK.Weil.powerSumBound
