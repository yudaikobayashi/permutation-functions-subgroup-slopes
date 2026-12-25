/-
Lemma 13 (other curves), part 3: characters `χ` with `χ^k = 1` (identity (eq:ind)),
and the bilinear bound for the matrix `M` (without spectral norms).
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate ComplexConjugate

open scoped Classical

namespace IndexK

noncomputable section

namespace LX

section Chars

variable {p : ℕ} [Fact p.Prime]

/-- The multiplicative characters `χ` of `F_p` with `χ^k = 1`. -/
def charsK (p k : ℕ) [Fact p.Prime] : Finset (MulChar (ZMod p) ℂ) :=
  (Set.toFinite {χ : MulChar (ZMod p) ℂ | χ ^ k = 1}).toFinset

theorem mem_charsK {k : ℕ} {χ : MulChar (ZMod p) ℂ} : χ ∈ charsK p k ↔ χ ^ k = 1 := by
  unfold charsK
  rw [Set.Finite.mem_toFinset]
  rfl

theorem one_mem_charsK {k : ℕ} : (1 : MulChar (ZMod p) ℂ) ∈ charsK p k :=
  mem_charsK.mpr (one_pow k)

theorem card_charsK_le {k : ℕ} (hk : 0 < k) : (charsK p k).card ≤ k := by
  haveI : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ⟩ := MulChar.mulEquiv_units (ZMod p) ℂ
  refine le_trans (Finset.card_le_card_of_injOn φ ?_ (φ.injective.injOn))
    (IsCyclic.card_pow_eq_one_le (α := (ZMod p)ˣ) hk)
  intro χ hχ
  have h := mem_charsK.mp (Finset.mem_coe.mp hχ)
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
  rw [← map_pow, h, map_one]

/-- Identity (eq:ind) for `u ∉ C`: the sum of `χ(u)` over the `χ` with `χ^k = 1` vanishes. -/
theorem sum_charsK_eq_zero {k e : ℕ} (hp : p = k * e + 1) {u : ZMod p} (hu : u ≠ 0)
    (hue : u ^ e ≠ 1) : ∑ χ ∈ charsK p k, χ u = 0 := by
  haveI : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨ψ, hψ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod p) ℂ hue
  set χ₀ : MulChar (ZMod p) ℂ := ψ ^ e with hχ₀
  have hk : χ₀ ^ k = 1 := by
    rw [hχ₀, ← pow_mul, mul_comm]
    have h1 : ψ ^ Fintype.card (ZMod p)ˣ = 1 := MulChar.pow_card_eq_one ψ
    rw [ZMod.card_units p] at h1
    have e1 : k * e = p - 1 := by omega
    rw [e1]
    exact h1
  have hval : χ₀ u ≠ 1 := by
    obtain ⟨v, rfl⟩ := isUnit_iff_ne_zero.mpr hu
    rw [hχ₀, MulChar.pow_apply_coe, ← map_pow]
    exact hψ
  have hsum : ∑ χ ∈ charsK p k, χ u = χ₀ u * ∑ χ ∈ charsK p k, χ u := by
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Equiv.mulLeft χ₀⁻¹) ?_ ?_
    · intro χ
      rw [mem_charsK, mem_charsK, Equiv.coe_mulLeft, mul_pow, inv_pow, hk, inv_one, one_mul]
    · intro χ _
      rw [Equiv.coe_mulLeft, ← MulChar.mul_apply, mul_inv_cancel_left]
  have h0 : (1 - χ₀ u) * ∑ χ ∈ charsK p k, χ u = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact hsum
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hval.symm)

theorem char_mul_conj (χ : MulChar (ZMod p) ℂ) (u : ZMod p) {v : ZMod p} (hv : v ≠ 0) :
    χ u * conj (χ v) = χ (u / v) := by
  have h1 : conj (χ v) = (χ v)⁻¹ := by
    rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have hχv : χ v ≠ 0 := by
    intro h0
    have h2 : χ v * χ v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hv, map_one]
    rw [h0, zero_mul] at h2
    exact zero_ne_one h2
  have h3 : u / v * v = u := by field_simp
  rw [h1, eq_comm, eq_mul_inv_iff_mul_eq₀ hχv, ← map_mul, h3]

theorem char_norm_le_one (χ : MulChar (ZMod p) ℂ) (a : ZMod p) : ‖χ a‖ ≤ 1 :=
  DirichletCharacter.norm_le_one χ a

end Chars

section Bilinear

/-- The bilinear bound `|u^T M v| ≤ n' √(2N + n' c₂)` of the proof of Lemma 13, where `v` is the
indicator vector of a set `V` of at most `n'` columns; proved by Cauchy–Schwarz and the bound of
the row sums of `M M^*`. -/
theorem bilinear_bound {ι 𝒬 : Type*} [Fintype 𝒬] (A : Finset ι) (M : ι → 𝒬 → ℂ)
    (hM : ∀ P Q, ‖M P Q‖ ≤ 1) (V : Finset 𝒬) (hV : V.card ≤ A.card)
    (N c : ℝ) (hN : (Fintype.card 𝒬 : ℝ) ≤ N) (hc : 0 ≤ c) (bad : ι → ι → Prop)
    (hbad : ∀ P ∈ A, ∀ P' ∈ A, ∀ P'' ∈ A, P' ≠ P → P'' ≠ P → bad P P' → bad P P'' → P' = P'')
    (hgood : ∀ P ∈ A, ∀ P' ∈ A, P ≠ P' → ¬ bad P P' →
      ‖∑ Q, M P Q * conj (M P' Q)‖ ≤ c) :
    ‖∑ P ∈ A, ∑ Q ∈ V, M P Q‖ ≤ A.card * Real.sqrt (2 * N + A.card * c) := by
  set n : ℝ := (A.card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  set u : 𝒬 → ℂ := fun Q => ∑ P ∈ A, M P Q with hu
  set E : ι → ι → ℂ := fun P P' => ∑ Q, M P Q * conj (M P' Q) with hE
  have hEN : ∀ P P', ‖E P P'‖ ≤ N := by
    intro P P'
    refine le_trans (norm_sum_le _ _) (le_trans ?_ hN)
    calc ∑ Q, ‖M P Q * conj (M P' Q)‖ ≤ ∑ _Q : 𝒬, (1 : ℝ) := by
          refine Finset.sum_le_sum fun Q _ => ?_
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_one₀ (hM P Q) (norm_nonneg _) (hM P' Q)
      _ = Fintype.card 𝒬 := by simp
  have hEsymm : ∀ P P', ‖E P' P‖ = ‖E P P'‖ := by
    intro P P'
    have h1 : E P' P = conj (E P P') := by
      simp only [hE, map_sum, map_mul, Complex.conj_conj]
      exact Finset.sum_congr rfl fun Q _ => mul_comm _ _
    rw [h1, Complex.norm_conj]
  have hEc : ∀ P ∈ A, ∀ P' ∈ A, P ≠ P' → ¬ (bad P P' ∧ bad P' P) → ‖E P P'‖ ≤ c := by
    intro P hP P' hP' hne hb
    by_cases h1 : bad P P'
    · have h2 : ¬ bad P' P := fun h => hb ⟨h1, h⟩
      rw [← hEsymm]
      exact hgood P' hP' P hP hne.symm h2
    · exact hgood P hP P' hP' hne h1
  have hrow : ∀ P ∈ A, ∑ P' ∈ A, ‖E P P'‖ ≤ 2 * N + n * c := by
    intro P hP
    set B : Finset ι := insert P (A.filter (fun P' => P' ≠ P ∧ bad P P' ∧ bad P' P)) with hB
    have hBcard : B.card ≤ 2 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      have h1 : (A.filter (fun P' => P' ≠ P ∧ bad P P' ∧ bad P' P)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact hbad P hP a ha.1 b hb.1 ha.2.1 hb.2.1 ha.2.2.1 hb.2.2.1
      omega
    have hterm : ∀ P' ∈ A, ‖E P P'‖ ≤ (if P' ∈ B then N else 0) + c := by
      intro P' hP'
      by_cases hPB : P' ∈ B
      · rw [if_pos hPB]
        linarith [hEN P P']
      · rw [if_neg hPB, zero_add]
        have hne : P ≠ P' := fun h =>
          hPB (by rw [hB]; exact Finset.mem_insert.mpr (Or.inl h.symm))
        refine hEc P hP P' hP' hne (fun hb => hPB ?_)
        rw [hB]
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hP', hne.symm, hb.1, hb.2⟩)
    calc ∑ P' ∈ A, ‖E P P'‖ ≤ ∑ P' ∈ A, ((if P' ∈ B then N else 0) + c) :=
          Finset.sum_le_sum hterm
      _ = (A.filter (fun P' => P' ∈ B)).card * N + n * c := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ 2 * N + n * c := by
          have h1 : (A.filter (fun P' => P' ∈ B)).card ≤ B.card :=
            Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
          have h2 : ((A.filter (fun P' => P' ∈ B)).card : ℝ) ≤ 2 := by
            exact_mod_cast le_trans h1 hBcard
          have h3 := mul_le_mul_of_nonneg_right h2 hN0
          linarith
  have hsq : (∑ Q, ‖u Q‖ ^ 2 : ℝ) ≤ n * (2 * N + n * c) := by
    have hQ : ∀ Q, ((‖u Q‖ : ℂ)) ^ 2 = ∑ P ∈ A, ∑ P' ∈ A, M P Q * conj (M P' Q) := by
      intro Q
      rw [← Complex.mul_conj']
      show (∑ P ∈ A, M P Q) * conj (∑ P ∈ A, M P Q) = _
      rw [map_sum, Finset.sum_mul_sum]
    have hcast : ((∑ Q, ‖u Q‖ ^ 2 : ℝ) : ℂ) = ∑ P ∈ A, ∑ P' ∈ A, E P P' := by
      push_cast
      simp only [hQ, hE]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun P _ => Finset.sum_comm
    have hnorm : (∑ Q, ‖u Q‖ ^ 2 : ℝ) = ‖∑ P ∈ A, ∑ P' ∈ A, E P P'‖ := by
      rw [← hcast, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun Q _ => sq_nonneg _)]
    rw [hnorm]
    calc ‖∑ P ∈ A, ∑ P' ∈ A, E P P'‖ ≤ ∑ P ∈ A, ∑ P' ∈ A, ‖E P P'‖ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun P _ => norm_sum_le _ _)
      _ ≤ ∑ _P ∈ A, (2 * N + n * c) := Finset.sum_le_sum hrow
      _ = n * (2 * N + n * c) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hw : 0 ≤ 2 * N + n * c := add_nonneg (by linarith) (mul_nonneg hn0 hc)
  have hmain : ‖∑ P ∈ A, ∑ Q ∈ V, M P Q‖ ^ 2 ≤ (n * Real.sqrt (2 * N + n * c)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw]
    have h1 : ‖∑ P ∈ A, ∑ Q ∈ V, M P Q‖ ≤ ∑ Q ∈ V, ‖u Q‖ := by
      rw [Finset.sum_comm]
      exact norm_sum_le _ _
    have h2 : (∑ Q ∈ V, ‖u Q‖) ^ 2 ≤ V.card * ∑ Q ∈ V, ‖u Q‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : ∑ Q ∈ V, ‖u Q‖ ^ 2 ≤ ∑ Q, ‖u Q‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    have h4 : (V.card : ℝ) ≤ n := Nat.cast_le.mpr hV
    calc ‖∑ P ∈ A, ∑ Q ∈ V, M P Q‖ ^ 2 ≤ (∑ Q ∈ V, ‖u Q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ V.card * ∑ Q ∈ V, ‖u Q‖ ^ 2 := h2
      _ ≤ n * (n * (2 * N + n * c)) :=
          mul_le_mul h4 (le_trans h3 hsq) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hn0
      _ = n ^ 2 * (2 * N + n * c) := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hn0 (Real.sqrt_nonneg _)) hmain

end Bilinear

end LX

end

end IndexK
