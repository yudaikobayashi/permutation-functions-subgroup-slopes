/-
Lemma 13 (other curves), part 5: the case `deg_x Ψ ≥ 2`.
-/
import IndexK.LemmaX.Part2
import IndexK.LemmaX.Part3

open Polynomial Polynomial.Bivariate ComplexConjugate

open scoped Classical

namespace IndexK

noncomputable section

namespace LX

/-- The quadratic inequality at the end of the proof of Lemma 13. -/
theorem quad_bound {m K1 c N : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K1) (hc : 0 ≤ c) (hN : 0 ≤ N)
    (h : m * (m - 1) ≤ K1 * (m * Real.sqrt (2 * N + m * c))) :
    m ≤ 2 + K1 ^ 2 * c + K1 * Real.sqrt (2 * N) := by
  have hs0 : 0 ≤ K1 * Real.sqrt (2 * N) := mul_nonneg hK (Real.sqrt_nonneg _)
  have hd0 : 0 ≤ K1 ^ 2 * c := mul_nonneg (sq_nonneg _) hc
  have hs2 : (K1 * Real.sqrt (2 * N)) ^ 2 = K1 ^ 2 * (2 * N) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  generalize K1 * Real.sqrt (2 * N) = s at hs0 hs2 ⊢
  by_contra hcon
  push_neg at hcon
  have hm2 : 2 < m := by linarith
  have hw : 0 ≤ 2 * N + m * c := add_nonneg (by linarith) (mul_nonneg hm hc)
  have h1 : m - 1 ≤ K1 * Real.sqrt (2 * N + m * c) := by
    have h0 : m * (m - 1) ≤ m * (K1 * Real.sqrt (2 * N + m * c)) := by linarith
    exact le_of_mul_le_mul_left h0 (by linarith)
  have h2 : (m - 1) ^ 2 ≤ K1 ^ 2 * (2 * N + m * c) := by
    have h0 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ m - 1) h1 2
    rwa [mul_pow, Real.sq_sqrt hw] at h0
  have a1 : 0 < (m - 1) * ((m - 1) - (1 + K1 ^ 2 * c + s)) :=
    mul_pos (by linarith) (by linarith)
  have a2 : 0 ≤ s * ((m - 1) - s) := mul_nonneg hs0 (by linarith)
  nlinarith [a1, a2, h2, hs2]

theorem main_core {p k e : ℕ} [Fact p.Prime] (hRes : LemmaRes (AlgebraicClosure (ZMod p)))
    (hk : 2 ≤ k) (hp : p = k * e + 1)
    (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ) (Ψ : (ZMod p)[X][Y]) (hΨ : AbsIrred Ψ)
    (hα : 2 ≤ degX Ψ) (hβ : 1 ≤ Ψ.natDegree) (hαp : degX Ψ < p)
    {𝒬 : Type} [Fintype 𝒬] (pt : 𝒬 → ZMod p × ZMod p)
    (hcard : (Fintype.card 𝒬 : ℝ) ≤
        p + 1 + 2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p)
    (huniq : ∀ P, GoodPt Ψ P → ∃! Q, pt Q = P)
    (hsum : ∀ χ : MulChar (ZMod p) ℂ, χ ≠ 1 → ∀ P P' : ZMod p × ZMod p,
        GoodPt Ψ P → GoodPt Ψ P' → P.1 ≠ P'.1 → P.2 ≠ P'.2 →
        ¬ (degX Ψ = 2 ∧ Ψ.evalEval P'.1 P.2 = 0) →
        ‖∑ Q, χ ((pt Q).2 - P.2) * conj (χ ((pt Q).1 - P.1)) *
            conj (χ ((pt Q).2 - P'.2)) * χ ((pt Q).1 - P'.1)‖ ≤
          2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p + degX Ψ + Ψ.natDegree) :
    (((zerosOn Γ Ψ).card : ℝ) ≤
        ((k : ℝ) - 1) ^ 2 *
            (2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p + degX Ψ + Ψ.natDegree) +
          ((k : ℝ) - 1) *
            Real.sqrt (2 * (p + 1 +
              2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p)) +
          2 * (degX Ψ : ℝ) * Ψ.natDegree + 2) := by
  have hα1 : (1 : ℝ) ≤ (degX Ψ : ℝ) := by exact_mod_cast (by omega : 1 ≤ degX Ψ)
  have hβ1 : (1 : ℝ) ≤ (Ψ.natDegree : ℝ) := by exact_mod_cast hβ
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hN0 : 0 ≤ (p : ℝ) + 1 +
      2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p := by
    have h1 : 0 ≤ 2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)) hsp
    have h2 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    linarith
  have hc0 : 0 ≤ 2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p + degX Ψ + Ψ.natDegree := by
    have h1 : 0 ≤ 2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)) hsp
    linarith
  generalize hNdef : (p : ℝ) + 1 +
      2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p = N at hcard hN0 ⊢
  generalize hc₂def : 2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p + degX Ψ + Ψ.natDegree = c₂
    at hsum hc0 ⊢
  -- the good points
  set A' : Finset (ZMod p × ZMod p) := (zerosOn Γ Ψ).filter (fun P => GoodPt Ψ P) with hA'
  have hA'mem : ∀ P ∈ A', P ∈ Γ ∧ GoodPt Ψ P := by
    intro P hP
    rw [hA', Finset.mem_filter, mem_zerosOn] at hP
    exact ⟨hP.1.1, hP.2⟩
  have hne_x : ∀ P ∈ A', ∀ P' ∈ A', P ≠ P' → P'.1 - P.1 ≠ 0 := by
    intro P hP P' hP' hne h
    exact hne (hΓ.x_inj P (hA'mem P hP).1 P' (hA'mem P' hP').1 (sub_eq_zero.mp h).symm)
  have hne_y : ∀ P ∈ A', ∀ P' ∈ A', P ≠ P' → P'.2 - P.2 ≠ 0 := by
    intro P hP P' hP' hne h
    exact hne (hΓ.y_inj P (hA'mem P hP).1 P' (hA'mem P' hP').1 (sub_eq_zero.mp h).symm)
  -- the columns `Q_P`
  set V : Finset 𝒬 := Finset.univ.filter (fun Q => pt Q ∈ A') with hVdef
  have hVmem : ∀ Q, Q ∈ V ↔ pt Q ∈ A' := by
    intro Q
    rw [hVdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hptinj : ∀ Q ∈ V, ∀ Q' ∈ V, pt Q = pt Q' → Q = Q' := by
    intro Q hQ Q' _ h
    exact (huniq (pt Q) (hA'mem _ ((hVmem Q).mp hQ)).2).unique rfl h.symm
  have hVcard : V.card ≤ A'.card := by
    refine Finset.card_le_card_of_injOn pt ?_ ?_
    · intro Q hQ
      exact Finset.mem_coe.mpr ((hVmem Q).mp (Finset.mem_coe.mp hQ))
    · intro Q hQ Q' hQ' h
      exact hptinj Q (Finset.mem_coe.mp hQ) Q' (Finset.mem_coe.mp hQ') h
  have hn0 : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
  -- the sums over ordered pairs
  have hSbound : ∀ χ : MulChar (ZMod p) ℂ, χ ≠ 1 →
      ‖∑ P ∈ A', ∑ P' ∈ A'.erase P, χ (P'.2 - P.2) * conj (χ (P'.1 - P.1))‖ ≤
        (A'.card : ℝ) * Real.sqrt (2 * N + (A'.card : ℝ) * c₂) := by
    intro χ hχ
    have hbil : ‖∑ P ∈ A', ∑ Q ∈ V, (χ ((pt Q).2 - P.2) * conj (χ ((pt Q).1 - P.1)))‖ ≤
        (A'.card : ℝ) * Real.sqrt (2 * N + (A'.card : ℝ) * c₂) := by
      refine bilinear_bound A' (fun P Q => χ ((pt Q).2 - P.2) * conj (χ ((pt Q).1 - P.1)))
        ?_ V hVcard N c₂ hcard hc0 (fun P P' => degX Ψ = 2 ∧ Ψ.evalEval P'.1 P.2 = 0) ?_ ?_
      · intro P Q
        show ‖χ ((pt Q).2 - P.2) * conj (χ ((pt Q).1 - P.1))‖ ≤ 1
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_one₀ (char_norm_le_one _ _) (norm_nonneg _) (char_norm_le_one _ _)
      · intro P hP P' hP' P'' hP'' h1 h2 hb1 hb2
        by_contra hne
        have hx12 : P'.1 ≠ P''.1 := fun h =>
          hne (hΓ.x_inj P' (hA'mem P' hP').1 P'' (hA'mem P'' hP'').1 h)
        have hx1 : P'.1 ≠ P.1 := fun h =>
          h1 (hΓ.x_inj P' (hA'mem P' hP').1 P (hA'mem P hP).1 h)
        have hx2 : P''.1 ≠ P.1 := fun h =>
          h2 (hΓ.x_inj P'' (hA'mem P'' hP'').1 P (hA'mem P hP).1 h)
        have hg := (hA'mem P hP).2
        have hgne : Ψ.eval (C P.2) ≠ 0 := by
          intro h0
          have h3 := hg.2.1
          rw [h0, natDegree_zero] at h3
          omega
        have hsub : ({P.1, P'.1, P''.1} : Finset (ZMod p)).val ⊆ (Ψ.eval (C P.2)).roots := by
          intro z hz
          have hz' : z ∈ ({P.1, P'.1, P''.1} : Finset (ZMod p)) := hz
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hz'
          rw [mem_roots hgne]
          rcases hz' with h | h | h
          · rw [h]; exact hg.1
          · rw [h]; exact hb1.2
          · rw [h]; exact hb2.2
        have hc3 := card_le_degree_of_subset_roots hsub
        rw [Finset.card_eq_three.mpr ⟨_, _, _, hx1.symm, hx2.symm, hx12, rfl⟩, hg.2.1,
          hb1.1] at hc3
        omega
      · intro P hP P' hP' hne hnb
        refine le_trans (le_of_eq ?_) (hsum χ hχ P P' (hA'mem P hP).2 (hA'mem P' hP').2
          (fun h => hne (hΓ.x_inj P (hA'mem P hP).1 P' (hA'mem P' hP').1 h))
          (fun h => hne (hΓ.y_inj P (hA'mem P hP).1 P' (hA'mem P' hP').1 h)) hnb)
        congr 1
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [map_mul, Complex.conj_conj, ← mul_assoc]
    have hS : ∑ P ∈ A', ∑ P' ∈ A'.erase P, χ (P'.2 - P.2) * conj (χ (P'.1 - P.1)) =
        ∑ P ∈ A', ∑ Q ∈ V, (χ ((pt Q).2 - P.2) * conj (χ ((pt Q).1 - P.1))) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have h0 : χ (P.2 - P.2) * conj (χ (P.1 - P.1)) = 0 := by
        rw [sub_self, MulChar.map_zero, zero_mul]
      rw [Finset.sum_erase A' (f := fun P' => χ (P'.2 - P.2) * conj (χ (P'.1 - P.1))) h0]
      symm
      refine Finset.sum_nbij pt ?_ ?_ ?_ ?_
      · intro Q hQ
        exact (hVmem Q).mp hQ
      · intro Q hQ Q' hQ' h
        exact hptinj Q (Finset.mem_coe.mp hQ) Q' (Finset.mem_coe.mp hQ') h
      · intro P' hP'
        obtain ⟨Q, hQ, _⟩ := huniq P' (hA'mem P' (Finset.mem_coe.mp hP')).2
        refine ⟨Q, Finset.mem_coe.mpr ((hVmem Q).mpr ?_), hQ⟩
        rw [hQ]
        exact Finset.mem_coe.mp hP'
      · intro Q _
        rfl
    rw [hS]
    exact hbil
  have hS1 : ∑ P ∈ A', ∑ P' ∈ A'.erase P, (1 : MulChar (ZMod p) ℂ) (P'.2 - P.2) *
      conj ((1 : MulChar (ZMod p) ℂ) (P'.1 - P.1)) = (A'.card : ℂ) * ((A'.card - 1 : ℕ) : ℂ) := by
    have h1 : ∀ P ∈ A', ∑ P' ∈ A'.erase P, (1 : MulChar (ZMod p) ℂ) (P'.2 - P.2) *
        conj ((1 : MulChar (ZMod p) ℂ) (P'.1 - P.1)) = ((A'.card - 1 : ℕ) : ℂ) := by
      intro P hP
      calc ∑ P' ∈ A'.erase P, (1 : MulChar (ZMod p) ℂ) (P'.2 - P.2) *
            conj ((1 : MulChar (ZMod p) ℂ) (P'.1 - P.1))
          = ∑ _P' ∈ A'.erase P, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun P' hP' => ?_
            have hP'A := Finset.mem_of_mem_erase hP'
            have hne : P ≠ P' := (Finset.ne_of_mem_erase hP').symm
            rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (hne_y P hP P' hP'A hne)),
              MulChar.one_apply (isUnit_iff_ne_zero.mpr (hne_x P hP P' hP'A hne)), map_one,
              mul_one]
        _ = ((A'.card - 1 : ℕ) : ℂ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hP, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hSsum : ∑ χ ∈ charsK p k, ∑ P ∈ A', ∑ P' ∈ A'.erase P,
      χ (P'.2 - P.2) * conj (χ (P'.1 - P.1)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun P hP => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun P' hP' => ?_
    have hP'A := Finset.mem_of_mem_erase hP'
    have hne : P ≠ P' := (Finset.ne_of_mem_erase hP').symm
    have hv := hne_x P hP P' hP'A hne
    have hu := hne_y P hP P' hP'A hne
    have hw : (P'.2 - P.2) / (P'.1 - P.1) ≠ 0 := div_ne_zero hu hv
    have hmul : P'.2 - P.2 = (P'.2 - P.2) / (P'.1 - P.1) * (P'.1 - P.1) := by
      field_simp
    have hwe : ((P'.2 - P.2) / (P'.1 - P.1)) ^ e ≠ 1 := fun h =>
      hΓ.slope P (hA'mem P hP).1 P' (hA'mem P' hP'A).1 hne _ h hmul
    rw [← sum_charsK_eq_zero hp hw hwe]
    exact Finset.sum_congr rfl fun χ _ => char_mul_conj χ _ hv
  -- conclusion
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnR : 0 ≤ (A'.card : ℝ) * Real.sqrt (2 * N + (A'.card : ℝ) * c₂) :=
    mul_nonneg hn0 (Real.sqrt_nonneg _)
  have hineq : (A'.card : ℝ) * ((A'.card : ℝ) - 1) ≤
      ((k : ℝ) - 1) * ((A'.card : ℝ) * Real.sqrt (2 * N + (A'.card : ℝ) * c₂)) := by
    have h1 := Finset.add_sum_erase (charsK p k) (fun χ : MulChar (ZMod p) ℂ =>
      ∑ P ∈ A', ∑ P' ∈ A'.erase P, χ (P'.2 - P.2) * conj (χ (P'.1 - P.1)))
      (one_mem_charsK (p := p) (k := k))
    rw [hSsum] at h1
    have h1' := eq_neg_of_add_eq_zero_left h1
    have h2 : ‖(A'.card : ℂ) * ((A'.card - 1 : ℕ) : ℂ)‖ ≤
        ∑ χ ∈ (charsK p k).erase 1, ‖∑ P ∈ A', ∑ P' ∈ A'.erase P,
          χ (P'.2 - P.2) * conj (χ (P'.1 - P.1))‖ := by
      rw [← hS1, h1', norm_neg]
      exact norm_sum_le _ _
    have h3 : ∑ χ ∈ (charsK p k).erase 1, ‖∑ P ∈ A', ∑ P' ∈ A'.erase P,
          χ (P'.2 - P.2) * conj (χ (P'.1 - P.1))‖ ≤
        ∑ _χ ∈ (charsK p k).erase 1,
          (A'.card : ℝ) * Real.sqrt (2 * N + (A'.card : ℝ) * c₂) :=
      Finset.sum_le_sum fun χ hχ => hSbound χ (Finset.ne_of_mem_erase hχ)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem one_mem_charsK] at h3
    have h4 : (((charsK p k).card - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
      have h5 := card_charsK_le (p := p) (by omega : 0 < k)
      have h6 := Finset.card_pos.mpr ⟨1, one_mem_charsK (p := p) (k := k)⟩
      have h7 : (charsK p k).card - 1 + 1 ≤ k := by omega
      have h8 : (((charsK p k).card - 1 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h7
      linarith
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h2
    have h7 : (A'.card : ℝ) - 1 ≤ ((A'.card - 1 : ℕ) : ℝ) := by
      have h8 : A'.card ≤ A'.card - 1 + 1 := by omega
      have h9 : (A'.card : ℝ) ≤ ((A'.card - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h8
      linarith
    calc (A'.card : ℝ) * ((A'.card : ℝ) - 1)
        ≤ (A'.card : ℝ) * ((A'.card - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h7 hn0
      _ ≤ _ := h2
      _ ≤ (((charsK p k).card - 1 : ℕ) : ℝ) *
            ((A'.card : ℝ) * Real.sqrt (2 * N + (A'.card : ℝ) * c₂)) := h3
      _ ≤ ((k : ℝ) - 1) * ((A'.card : ℝ) * Real.sqrt (2 * N + (A'.card : ℝ) * c₂)) :=
          mul_le_mul_of_nonneg_right h4 hnR
  have hquad := quad_bound hn0 hk1 hc0 hN0 hineq
  have hsplit : (zerosOn Γ Ψ).card =
      A'.card + ((zerosOn Γ Ψ).filter (fun P => ¬ GoodPt Ψ P)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hbadc := card_notGood_le hRes Ψ hΨ (by omega) hαp Γ hΓ.y_inj
  have h8 : ((zerosOn Γ Ψ).card : ℝ) ≤ (A'.card : ℝ) + 2 * (degX Ψ : ℝ) * Ψ.natDegree := by
    have h9 : (((zerosOn Γ Ψ).filter (fun P => ¬ GoodPt Ψ P)).card : ℝ) ≤
        2 * (degX Ψ : ℝ) * Ψ.natDegree := by exact_mod_cast hbadc
    have h10 : ((zerosOn Γ Ψ).card : ℝ) =
        (A'.card : ℝ) + (((zerosOn Γ Ψ).filter (fun P => ¬ GoodPt Ψ P)).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  linarith

theorem main_case (p k e : ℕ) [Fact p.Prime] (CW : CurveWeil p)
    (hRes : LemmaRes (AlgebraicClosure (ZMod p))) (hk : 2 ≤ k) (hp : p = k * e + 1)
    (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ) (Ψ : (ZMod p)[X][Y]) (hΨ : AbsIrred Ψ)
    (hα : 2 ≤ degX Ψ) (hβ : 1 ≤ Ψ.natDegree) (hαp : degX Ψ < p) (hβp : Ψ.natDegree < p) :
    (((zerosOn Γ Ψ).card : ℝ) ≤
        ((k : ℝ) - 1) ^ 2 *
            (2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p + degX Ψ + Ψ.natDegree) +
          ((k : ℝ) - 1) *
            Real.sqrt (2 * (p + 1 +
              2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p)) +
          2 * (degX Ψ : ℝ) * Ψ.natDegree + 2) := by
  obtain ⟨𝒬, inst, pt, _, hcard, huniq, hsum⟩ := CW Ψ hΨ hα hβ hαp hβp
  exact @main_core p k e _ hRes hk hp Γ hΓ Ψ hΨ hα hβ hαp 𝒬 inst pt hcard huniq hsum

end LX

end

end IndexK
