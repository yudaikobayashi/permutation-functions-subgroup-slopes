import IndexK.LemmaL.Part1

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemmaLProof

variable {p : ℕ} [Fact p.Prime]

/-- Case (iii) of the proof of Lemma 10: the number of `c ∈ C` with `σ(c) ∈ C`, for
`σ(z) = (α z + β)/(z - b)`, `b ≠ 0`, `α b + β ≠ 0`. -/
theorem countBound (hW : LemmaW p) (k e : ℕ) (hk : 1 ≤ k) (hp : p = k * e + 1)
    (α β b : ZMod p) (hb : b ≠ 0) (hdet : α * b + β ≠ 0) :
    (k : ℝ) * ((Finset.univ.filter
        (fun c : ZMod p => c ^ e = 1 ∧ ((α * c + β) / (c - b)) ^ e = 1)).card : ℝ) ≤
      e + 2 * k * Real.sqrt p := by
  have hk0 : k ≠ 0 := by omega
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, Nat.mul_zero] at hp
      exact (Fact.out : p.Prime).one_lt.ne' hp
    · exact h
  have hkF : ((k : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h1 := Nat.le_of_dvd (by omega) h
    have h2 : k ≤ k * e := Nat.le_mul_of_pos_right k he
    omega
  obtain ⟨ι, hι⟩ : ∃ ι : ZMod p →+* AlgebraicClosure (ZMod p),
      ι = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : (ZMod p)[X], A = C α * X ^ k + C β := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (ZMod p)[X], B = X ^ k - C b := ⟨_, rfl⟩
  have hBsep : B.Separable := by rw [hB]; exact separable_X_pow_sub_C b hkF hb
  have hBmap : (B.map ι).Separable := hBsep.map
  have hB0 : B ≠ 0 := by rw [hB]; exact (monic_X_pow_sub_C b hk0).ne_zero
  have hBdeg : B.natDegree = k := by rw [hB]; exact natDegree_X_pow_sub_C b
  have hAdeg : A.natDegree ≤ k := by
    rw [hA]
    exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le α k)
      (by rw [natDegree_C]; omega)
  have hevalA : ∀ t : ZMod p, A.eval t = α * t ^ k + β := by
    intro t; rw [hA]; simp
  have hevalB : ∀ t : ZMod p, B.eval t = t ^ k - b := by
    intro t; rw [hB]; simp
  have hA0 : A ≠ 0 := by
    intro h
    have h0 : α * 0 ^ k + β = 0 := by rw [← hevalA, h, eval_zero]
    have h1 : α * 1 ^ k + β = 0 := by rw [← hevalA, h, eval_zero]
    rw [zero_pow hk0, mul_zero, zero_add] at h0
    rw [one_pow, mul_one, h0, add_zero] at h1
    apply hdet
    rw [h1, h0]; ring
  have hAB0 : A * B ≠ 0 := mul_ne_zero hA0 hB0
  have hcop : IsCoprime A B := by
    refine ⟨C (α * b + β)⁻¹, -(C (α * b + β)⁻¹ * C α), ?_⟩
    have hd : C (α * b + β)⁻¹ * (C α * C b + C β) = (1 : (ZMod p)[X]) := by
      rw [← C_mul, ← C_add, ← C_mul, inv_mul_cancel₀ hdet, C_1]
    rw [hA, hB]
    linear_combination hd
  obtain ⟨Z, hZdef⟩ : ∃ Z : Finset (AlgebraicClosure (ZMod p)),
      Z = ((A * B).map ι).roots.toFinset := ⟨_, rfl⟩
  have hZ : ∀ z, ((A * B).map ι).IsRoot z → z ∈ Z := by
    intro z hz
    rw [hZdef]
    exact Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero hAB0)).mpr hz)
  have hZcard : Z.card ≤ 2 * k := by
    rw [hZdef]
    calc ((A * B).map ι).roots.toFinset.card
        ≤ Multiset.card ((A * B).map ι).roots := Multiset.toFinset_card_le _
      _ ≤ ((A * B).map ι).natDegree := card_roots' _
      _ ≤ (A * B).natDegree := natDegree_map_le
      _ ≤ A.natDegree + B.natDegree := natDegree_mul_le
      _ ≤ 2 * k := by omega
  obtain ⟨T, hTdef⟩ : ∃ T : Finset (ZMod p),
      T = Finset.univ.filter (fun t : ZMod p => ι t ∉ Z) := ⟨_, rfl⟩
  have hT : ∀ t : ZMod p, t ∈ T ↔ A.eval t ≠ 0 ∧ B.eval t ≠ 0 := by
    intro t
    rw [hTdef, Finset.mem_filter, hZdef, Multiset.mem_toFinset,
      mem_roots (Polynomial.map_ne_zero hAB0), IsRoot.def, eval_map_apply, map_eq_zero,
      eval_mul, mul_eq_zero, not_or]
    simp
  -- a simple root of B
  obtain ⟨z, hz⟩ : ∃ z, (B.map ι).IsRoot z := by
    apply IsAlgClosed.exists_root
    rw [degree_map, hB, degree_X_pow_sub_C (by omega) b]
    exact_mod_cast hk0
  have hmult : (B.map ι).rootMultiplicity z = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hBmap z)
      ((rootMultiplicity_pos (Polynomial.map_ne_zero hB0)).mpr hz)
  -- the character
  obtain ⟨ω, hω⟩ := MulChar.exists_mulChar_orderOf (ZMod p) (R := ℂ) (n := k)
    (by rw [ZMod.card p, hp, Nat.add_sub_cancel]; exact dvd_mul_right k e)
    (Complex.isPrimitiveRoot_exp k hk0)
  have hωk : ω ^ k = 1 := by rw [← hω]; exact pow_orderOf_eq_one ω
  have hRne : ∀ t ∈ T, A.eval t / B.eval t ≠ 0 := fun t ht =>
    div_ne_zero ((hT t).mp ht).1 ((hT t).mp ht).2
  have hpow : ∀ t ∈ T, ∀ i : ℕ,
      (ω ^ i) (A.eval t / B.eval t) = (ω (A.eval t / B.eval t)) ^ i := fun t ht i =>
    MulChar.pow_apply_coe ω i (Units.mk0 _ (hRne t ht))
  have hζk : ∀ t ∈ T, (ω (A.eval t / B.eval t)) ^ k = 1 := by
    intro t ht
    rw [← hpow t ht k, hωk]
    exact MulChar.one_apply_coe (Units.mk0 _ (hRne t ht))
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Finset (ZMod p),
      T₁ = T.filter (fun t => ω (A.eval t / B.eval t) = 1) := ⟨_, rfl⟩
  have hsum : ∑ i ∈ Finset.range k, ∑ t ∈ T, (ω ^ i) (A.eval t / B.eval t) =
      ((k * T₁.card : ℕ) : ℂ) := by
    rw [Finset.sum_comm]
    have h1 : ∀ t ∈ T, ∑ i ∈ Finset.range k, (ω ^ i) (A.eval t / B.eval t) =
        if ω (A.eval t / B.eval t) = 1 then (k : ℂ) else 0 := by
      intro t ht
      rw [← geom_root k _ (hζk t ht)]
      exact Finset.sum_congr rfl (fun i _ => hpow t ht i)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← hT₁, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  -- norm bound
  have hs1 : (1 : ℝ) ≤ Real.sqrt p := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hterm : ∀ i ∈ Finset.range k, ‖∑ t ∈ T, (ω ^ i) (A.eval t / B.eval t)‖ ≤
      (if i = 0 then (p : ℝ) else 0) + (2 * (k : ℝ) - 1) * Real.sqrt p := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hc0 : 0 ≤ (2 * (k : ℝ) - 1) * Real.sqrt p :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    by_cases hi0 : i = 0
    · rw [if_pos hi0, hi0]
      have h1 : ∑ t ∈ T, (ω ^ 0) (A.eval t / B.eval t) = (T.card : ℂ) := by
        rw [Finset.sum_congr rfl (fun t ht => (hpow t ht 0).trans (pow_zero _))]
        simp
      rw [h1, Complex.norm_natCast]
      have h2 : T.card ≤ p := (Finset.card_le_univ T).trans_eq (ZMod.card p)
      have h3 : (T.card : ℝ) ≤ p := by exact_mod_cast h2
      linarith
    · rw [if_neg hi0, zero_add]
      have hne : ω ^ i ≠ 1 := by
        apply pow_ne_one_of_lt_orderOf hi0
        rw [hω]; exact hik
      have h1 := hW (ω ^ i) hne A B hcop
        ⟨z, Or.inr (by
          rw [← hι, hmult, Nat.dvd_one, orderOf_eq_one_iff]
          exact hne)⟩ Z (by rw [← hι]; exact hZ)
      rw [← hι, ← hTdef] at h1
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have : (Z.card : ℝ) ≤ 2 * k := by exact_mod_cast hZcard
      linarith
  have hnorm : ((k * T₁.card : ℕ) : ℝ) ≤ p + k * ((2 * (k : ℝ) - 1) * Real.sqrt p) := by
    have h1 : ‖∑ i ∈ Finset.range k, ∑ t ∈ T, (ω ^ i) (A.eval t / B.eval t)‖ ≤
        ∑ i ∈ Finset.range k,
          ((if i = 0 then (p : ℝ) else 0) + (2 * (k : ℝ) - 1) * Real.sqrt p) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    rw [hsum, Complex.norm_natCast, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (by omega)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1
    exact h1
  -- fibres
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod p), S = Finset.univ.filter
      (fun c : ZMod p => c ^ e = 1 ∧ ((α * c + β) / (c - b)) ^ e = 1) := ⟨_, rfl⟩
  rw [← hS]
  have hfib : k * S.card ≤ T₁.card := by
    obtain ⟨s, hs⟩ : ∃ s : Finset (ZMod p),
        s = Finset.univ.filter (fun t : ZMod p => t ^ k ∈ S) := ⟨_, rfl⟩
    have hsub : s ⊆ T₁ := by
      intro t ht
      rw [hs, Finset.mem_filter, hS, Finset.mem_filter] at ht
      obtain ⟨_, _, hc1, hc2⟩ := ht
      have hne : (α * t ^ k + β) / (t ^ k - b) ≠ 0 := by
        intro h
        rw [h, zero_pow he.ne'] at hc2
        exact zero_ne_one hc2
      rw [hT₁, Finset.mem_filter, hT, hevalA, hevalB]
      exact ⟨div_ne_zero_iff.mp hne, omega_one k e hk hp ω hωk _ hc2⟩
    have hcard : s.card = ∑ c ∈ S, (s.filter (fun t => t ^ k = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun t : ZMod p => t ^ k) (fun t ht => by
        have := Finset.mem_coe.mp ht
        rw [hs, Finset.mem_filter] at this
        exact this.2)
    have hge : ∀ c ∈ S, k ≤ (s.filter (fun t => t ^ k = c)).card := by
      intro c hc
      have hc1 : c ^ e = 1 := by
        rw [hS, Finset.mem_filter] at hc
        exact hc.2.1
      refine (fiber_card k e hp c hc1).trans (Finset.card_le_card ?_)
      intro t ht
      have htc : t ^ k = c := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_filter, hs, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, by rw [htc]; exact hc⟩, htc⟩
    calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ S, (s.filter (fun t => t ^ k = c)).card := Finset.sum_le_sum hge
      _ = s.card := hcard.symm
      _ ≤ T₁.card := Finset.card_le_card hsub
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) * ((k : ℝ) * S.card) ≤ ((k * T₁.card : ℕ) : ℝ) := by
    have : k * (k * S.card) ≤ k * T₁.card := Nat.mul_le_mul_left k hfib
    exact_mod_cast this
  have hpR : (p : ℝ) = k * e + 1 := by rw [hp]; push_cast; ring
  have hks : (1 : ℝ) ≤ k * Real.sqrt p := by nlinarith
  have h2 : (k : ℝ) * ((k : ℝ) * S.card) ≤ k * (e + 2 * k * Real.sqrt p) := by
    nlinarith
  exact le_of_mul_le_mul_left h2 (by linarith)

end LemmaLProof
end IndexK
