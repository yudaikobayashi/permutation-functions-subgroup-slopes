/-
Second-moment (variance) bound used in the proof of the curve bound from point counts,
and the quadratic inequality at its end.  Mathlib only.
-/
import Mathlib

open scoped Classical

namespace IndexK

namespace LXC

/-- If `n ^ 2 ≤ a + n * E`, then `n ≤ E + √a`. -/
theorem quad_bound2 {n a E : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hE : 0 ≤ E)
    (h : n ^ 2 ≤ a + n * E) : n ≤ E + Real.sqrt a := by
  have hs0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hs2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha
  generalize Real.sqrt a = s at hs0 hs2 ⊢
  by_contra hcon
  push_neg at hcon
  have h1 : 0 < n - E - s := by linarith
  have h2 : 0 ≤ s * (n - E - s) := mul_nonneg hs0 h1.le
  have h3 : 0 < n * (n - E - s) + s * (n - E - s) + s * s - a + (a + n * E - n ^ 2) := by
    have : 0 < (n - E - s) * (n - E - s) := mul_pos h1 h1
    nlinarith [mul_nonneg hE h1.le, mul_nonneg hn h1.le]
  nlinarith

/-- The inner sum over `P` for a fixed `P'`. -/
theorem inner_bound {ι : Type*} (A : Finset ι) (G : ι → ι → ℝ) (bad : ι → ι → Prop)
    (U1 U2 : ℝ) (hU1 : 0 ≤ U1) (hU2 : 0 ≤ U2)
    (hbad : ∀ P' ∈ A, ∀ P ∈ A, ∀ P'' ∈ A, P ≠ P' → P'' ≠ P' → bad P P' → bad P'' P' → P = P'')
    (hG1 : ∀ P ∈ A, ∀ P' ∈ A, G P P' ≤ U1)
    (hG2 : ∀ P ∈ A, ∀ P' ∈ A, P ≠ P' → ¬ bad P P' → G P P' ≤ U2)
    (P' : ι) (hP' : P' ∈ A) :
    ∑ P ∈ A, G P P' ≤ 2 * U1 + ((A.card : ℝ) - 1) * U2 := by
  rw [← Finset.add_sum_erase A (fun P => G P P') hP']
  have hterm : ∀ P ∈ A.erase P', G P P' ≤ U2 + (if bad P P' then U1 else 0) := by
    intro P hP
    have hPA := Finset.mem_of_mem_erase hP
    have hne := Finset.ne_of_mem_erase hP
    by_cases hb : bad P P'
    · rw [if_pos hb]
      linarith [hG1 P hPA P' hP']
    · rw [if_neg hb]
      linarith [hG2 P hPA P' hP' hne hb]
  have hcard1 : ((A.erase P').filter (fun P => bad P P')).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun P hP P'' hP'' => ?_
    rw [Finset.mem_filter] at hP hP''
    exact hbad P' hP' P (Finset.mem_of_mem_erase hP.1) P'' (Finset.mem_of_mem_erase hP''.1)
      (Finset.ne_of_mem_erase hP.1) (Finset.ne_of_mem_erase hP''.1) hP.2 hP''.2
  have hsum : ∑ P ∈ A.erase P', G P P' ≤ ((A.card : ℝ) - 1) * U2 + U1 := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hP', nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have h1 : (((A.erase P').filter (fun P => bad P P')).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard1
    have h2 : (((A.erase P').filter (fun P => bad P P')).card : ℝ) * U1 ≤ 1 * U1 :=
      mul_le_mul_of_nonneg_right h1 hU1
    have h3 : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      have : 1 ≤ A.card := Finset.card_pos.mpr ⟨P', hP'⟩
      push_cast [Nat.cast_sub this]
      ring
    rw [h3]
    linarith
  linarith [hG1 P' hP' P' hP']

/-- Second-moment bound: the columns in `V` are zero, the row sums are at least `L1`, the
inner products of two rows are at most `U2`, except for the diagonal and at most one further
row for each row, where they are at most `U1`. -/
theorem var_bound {ι 𝒬 : Type*} [Fintype 𝒬] (A : Finset ι) (f : ι → 𝒬 → ℝ) (V : Finset 𝒬)
    (hV : A.card ≤ V.card) (hV0 : ∀ Q ∈ V, ∀ P ∈ A, f P Q = 0) (bad : ι → ι → Prop)
    (hbad : ∀ P' ∈ A, ∀ P ∈ A, ∀ P'' ∈ A, P ≠ P' → P'' ≠ P' → bad P P' → bad P'' P' → P = P'')
    (L1 U1 U2 N μ : ℝ) (hU1 : 0 ≤ U1) (hU2 : 0 ≤ U2) (hμ : 0 ≤ μ)
    (hN : (Fintype.card 𝒬 : ℝ) ≤ N) (hL : ∀ P ∈ A, L1 ≤ ∑ Q, f P Q)
    (hG1 : ∀ P ∈ A, ∀ P' ∈ A, ∑ Q, f P Q * f P' Q ≤ U1)
    (hG2 : ∀ P ∈ A, ∀ P' ∈ A, P ≠ P' → ¬ bad P P' → ∑ Q, f P Q * f P' Q ≤ U2) :
    (A.card : ℝ) * μ ^ 2 ≤
      (A.card : ℝ) * (2 * U1 + ((A.card : ℝ) - 1) * U2) - 2 * μ * ((A.card : ℝ) * L1) +
        μ ^ 2 * N := by
  -- the zero columns
  have h1 : (A.card : ℝ) * μ ^ 2 ≤ ∑ Q, ((∑ P ∈ A, f P Q) - μ) ^ 2 := by
    have hVs : ∑ Q ∈ V, ((∑ P ∈ A, f P Q) - μ) ^ 2 = (V.card : ℝ) * μ ^ 2 := by
      rw [Finset.sum_congr rfl (fun Q hQ => by
        rw [Finset.sum_eq_zero (fun P hP => hV0 Q hQ P hP), zero_sub, neg_sq]),
        Finset.sum_const, nsmul_eq_mul]
    have hle : ∑ Q ∈ V, ((∑ P ∈ A, f P Q) - μ) ^ 2 ≤ ∑ Q, ((∑ P ∈ A, f P Q) - μ) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun Q => sq_nonneg _
    have hc : (A.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV
    have := mul_le_mul_of_nonneg_right hc (sq_nonneg μ)
    linarith
  -- expansion of the square
  have h2 : ∑ Q, ((∑ P ∈ A, f P Q) - μ) ^ 2 =
      ∑ Q, (∑ P ∈ A, f P Q) * (∑ P ∈ A, f P Q) - 2 * μ * ∑ Q, ∑ P ∈ A, f P Q +
        μ ^ 2 * (Fintype.card 𝒬 : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : μ ^ 2 * (Fintype.card 𝒬 : ℝ) = ∑ _Q : 𝒬, μ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    ring
  -- the first moment
  have h3 : (A.card : ℝ) * L1 ≤ ∑ Q, ∑ P ∈ A, f P Q := by
    rw [Finset.sum_comm]
    have := Finset.sum_le_sum hL
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  -- the second moment
  have h4 : ∑ Q, (∑ P ∈ A, f P Q) * (∑ P ∈ A, f P Q) ≤
      (A.card : ℝ) * (2 * U1 + ((A.card : ℝ) - 1) * U2) := by
    have e1 : ∑ Q, (∑ P ∈ A, f P Q) * (∑ P ∈ A, f P Q) =
        ∑ P' ∈ A, ∑ P ∈ A, ∑ Q, f P Q * f P' Q := by
      rw [Finset.sum_congr rfl (fun Q _ => Finset.sum_mul_sum A A (fun P => f P Q)
        (fun P => f P Q)), Finset.sum_comm]
      rw [Finset.sum_comm (s := A) (t := A)]
      refine Finset.sum_congr rfl fun P' _ => ?_
      rw [Finset.sum_comm]
    rw [e1]
    have := Finset.sum_le_sum (inner_bound A (fun P P' => ∑ Q, f P Q * f P' Q) bad U1 U2
      hU1 hU2 hbad hG1 hG2)
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  have h5 : 2 * μ * ((A.card : ℝ) * L1) ≤ 2 * μ * ∑ Q, ∑ P ∈ A, f P Q :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h6 : μ ^ 2 * (Fintype.card 𝒬 : ℝ) ≤ μ ^ 2 * N := mul_le_mul_of_nonneg_left hN (sq_nonneg μ)
  linarith

end LXC

end IndexK
