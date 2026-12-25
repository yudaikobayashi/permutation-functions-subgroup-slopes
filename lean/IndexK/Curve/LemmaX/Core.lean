/-
The curve bound from point counts, case `deg_x Ψ ≥ 2`: the number of points of `Γ` on the
curve is at most `E + √(2k(p+1+E₁)) + 2αβ`, `E = E₂ + 2E₁ + (N - (p+1))`.
(Adapted from `IndexK/LemmaX/Part5.lean`; the character sums are replaced by point counts.)
-/
import IndexK.Curve.Defs
import IndexK.Curve.LemmaX.Var
import IndexK.LemmaX.Part2

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

noncomputable section

namespace LXC

open LX

theorem main_core2 {p k e : ℕ} [Fact p.Prime] (hRes : LemmaRes (AlgebraicClosure (ZMod p)))
    (hk : 2 ≤ k) (hp : p = k * e + 1)
    (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ) (Ψ : (ZMod p)[X][Y]) (hΨ : AbsIrred Ψ)
    (hα : 2 ≤ degX Ψ) (hαp : degX Ψ < p)
    {𝒬 : Type} [Fintype 𝒬] (pt : 𝒬 → ZMod p × ZMod p) (N E1 E2 : ℝ)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hNp : (p : ℝ) + 1 ≤ N)
    (hcard : (Fintype.card 𝒬 : ℝ) ≤ N)
    (huniq : ∀ P, GoodPt Ψ P → ∃! Q, pt Q = P)
    (h1 : ∀ P, GoodPt Ψ P →
        |(k : ℝ) * ((Finset.univ.filter (fun Q => InC p k P (pt Q))).card : ℝ) - (p + 1)| ≤ E1)
    (h2 : ∀ P P' : ZMod p × ZMod p, GoodPt Ψ P → GoodPt Ψ P' → P.1 ≠ P'.1 → P.2 ≠ P'.2 →
        ¬ (degX Ψ = 2 ∧ Ψ.evalEval P.1 P'.2 = 0) →
        |(k : ℝ) ^ 2 *
            ((Finset.univ.filter (fun Q => InC p k P (pt Q) ∧ InC p k P' (pt Q))).card : ℝ) -
            (p + 1)| ≤ E2) :
    ((zerosOn Γ Ψ).card : ℝ) ≤
      (E2 + 2 * E1 + (N - ((p : ℝ) + 1))) + Real.sqrt (2 * (k : ℝ) * ((p : ℝ) + 1 + E1)) +
        2 * (degX Ψ : ℝ) * Ψ.natDegree := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have he : (p - 1) / k = e := by
    rw [hp, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
  -- the good points
  set A' : Finset (ZMod p × ZMod p) := (zerosOn Γ Ψ).filter (fun P => GoodPt Ψ P) with hA'
  have hA'mem : ∀ P ∈ A', P ∈ Γ ∧ GoodPt Ψ P := by
    intro P hP
    rw [hA', Finset.mem_filter, mem_zerosOn] at hP
    exact ⟨hP.1.1, hP.2⟩
  -- the columns `Q_P`
  set V : Finset 𝒬 := Finset.univ.filter (fun Q => pt Q ∈ A') with hVdef
  have hVmem : ∀ Q, Q ∈ V ↔ pt Q ∈ A' := by
    intro Q
    rw [hVdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hVcard : A'.card ≤ V.card := by
    refine Finset.card_le_card_of_surjOn pt ?_
    intro P hP
    obtain ⟨Q, hQ, _⟩ := huniq P (hA'mem P (Finset.mem_coe.mp hP)).2
    refine ⟨Q, Finset.mem_coe.mpr ((hVmem Q).mpr ?_), hQ⟩
    rw [hQ]
    exact Finset.mem_coe.mp hP
  -- the indicator of `C`, multiplied by `k`
  let ind : ZMod p × ZMod p → 𝒬 → ℝ := fun P Q => if InC p k P (pt Q) then 1 else 0
  let f : ZMod p × ZMod p → 𝒬 → ℝ := fun P Q => (k : ℝ) * ind P Q
  have hrow : ∀ P, ∑ Q, f P Q =
      (k : ℝ) * ((Finset.univ.filter (fun Q => InC p k P (pt Q))).card : ℝ) := by
    intro P
    show ∑ Q, (k : ℝ) * (if InC p k P (pt Q) then (1 : ℝ) else 0) = _
    rw [← Finset.mul_sum, Finset.sum_boole]
  have hprod : ∀ P P', ∑ Q, f P Q * f P' Q = (k : ℝ) ^ 2 *
      ((Finset.univ.filter (fun Q => InC p k P (pt Q) ∧ InC p k P' (pt Q))).card : ℝ) := by
    intro P P'
    have hterm : ∀ Q, f P Q * f P' Q =
        (k : ℝ) ^ 2 * (if InC p k P (pt Q) ∧ InC p k P' (pt Q) then (1 : ℝ) else 0) := by
      intro Q
      show (k : ℝ) * (if InC p k P (pt Q) then (1 : ℝ) else 0) *
        ((k : ℝ) * (if InC p k P' (pt Q) then (1 : ℝ) else 0)) = _
      by_cases a : InC p k P (pt Q) <;> by_cases b : InC p k P' (pt Q) <;> simp [a, b, sq]
    rw [Finset.sum_congr rfl (fun Q _ => hterm Q), ← Finset.mul_sum, Finset.sum_boole]
  -- the zero columns
  have hV0 : ∀ Q ∈ V, ∀ P ∈ A', f P Q = 0 := by
    intro Q hQ P hP
    have hQA := (hVmem Q).mp hQ
    have hnot : ¬ InC p k P (pt Q) := by
      rintro ⟨hx, _, hpow⟩
      have hne : P ≠ pt Q := fun h => hx (by rw [h])
      rw [he] at hpow
      exact hΓ.slope P (hA'mem P hP).1 (pt Q) (hA'mem _ hQA).1 hne _ hpow
        (div_mul_cancel₀ _ (sub_ne_zero.mpr hx)).symm
    show (k : ℝ) * (if InC p k P (pt Q) then (1 : ℝ) else 0) = 0
    rw [if_neg hnot, mul_zero]
  -- bounds for rows
  have hr1 : ∀ P ∈ A', (p : ℝ) + 1 - E1 ≤ ∑ Q, f P Q ∧ ∑ Q, f P Q ≤ (p : ℝ) + 1 + E1 := by
    intro P hP
    have := abs_le.mp (h1 P (hA'mem P hP).2)
    rw [hrow]
    constructor <;> linarith [this.1, this.2]
  have hG1 : ∀ P ∈ A', ∀ P' ∈ A', ∑ Q, f P Q * f P' Q ≤ (k : ℝ) * ((p : ℝ) + 1 + E1) := by
    intro P hP P' _
    rw [hprod]
    have hsub : ((Finset.univ.filter
        (fun Q => InC p k P (pt Q) ∧ InC p k P' (pt Q))).card : ℝ) ≤
        ((Finset.univ.filter (fun Q => InC p k P (pt Q))).card : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun Q hQ => ?_)
      rw [Finset.mem_filter] at hQ ⊢
      exact ⟨hQ.1, hQ.2.1⟩
    have h3 := (hr1 P hP).2
    rw [hrow] at h3
    have h4 := mul_le_mul_of_nonneg_left hsub hkR.le
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) hkR.le
    calc (k : ℝ) ^ 2 * _ = (k : ℝ) * ((k : ℝ) * _) := by ring
      _ ≤ _ := h5
  have hG2 : ∀ P ∈ A', ∀ P' ∈ A', P ≠ P' → ¬ (degX Ψ = 2 ∧ Ψ.evalEval P.1 P'.2 = 0) →
      ∑ Q, f P Q * f P' Q ≤ (p : ℝ) + 1 + E2 := by
    intro P hP P' hP' hne hnb
    rw [hprod]
    have := abs_le.mp (h2 P P' (hA'mem P hP).2 (hA'mem P' hP').2
      (fun h => hne (hΓ.x_inj P (hA'mem P hP).1 P' (hA'mem P' hP').1 h))
      (fun h => hne (hΓ.y_inj P (hA'mem P hP).1 P' (hA'mem P' hP').1 h)) hnb)
    linarith [this.2]
  have hbad : ∀ P' ∈ A', ∀ P ∈ A', ∀ P'' ∈ A', P ≠ P' → P'' ≠ P' →
      (degX Ψ = 2 ∧ Ψ.evalEval P.1 P'.2 = 0) → (degX Ψ = 2 ∧ Ψ.evalEval P''.1 P'.2 = 0) →
      P = P'' := by
    intro P' hP' P hP P'' hP'' h1' h2' hb1 hb2
    by_contra hne
    have hx12 : P.1 ≠ P''.1 := fun h =>
      hne (hΓ.x_inj P (hA'mem P hP).1 P'' (hA'mem P'' hP'').1 h)
    have hx1 : P.1 ≠ P'.1 := fun h =>
      h1' (hΓ.x_inj P (hA'mem P hP).1 P' (hA'mem P' hP').1 h)
    have hx2 : P''.1 ≠ P'.1 := fun h =>
      h2' (hΓ.x_inj P'' (hA'mem P'' hP'').1 P' (hA'mem P' hP').1 h)
    have hg := (hA'mem P' hP').2
    have hgne : Ψ.eval (C P'.2) ≠ 0 := by
      intro h0
      have h3 := hg.2.1
      rw [h0, natDegree_zero] at h3
      omega
    have hsub : ({P'.1, P.1, P''.1} : Finset (ZMod p)).val ⊆ (Ψ.eval (C P'.2)).roots := by
      intro z hz
      have hz' : z ∈ ({P'.1, P.1, P''.1} : Finset (ZMod p)) := hz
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
  -- the second-moment bound
  have hn0 : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ (p : ℝ) + 1 + E1 := by linarith
  have key := var_bound A' f V hVcard hV0
    (fun P P' => degX Ψ = 2 ∧ Ψ.evalEval P.1 P'.2 = 0) hbad
    ((p : ℝ) + 1 - E1) ((k : ℝ) * ((p : ℝ) + 1 + E1)) ((p : ℝ) + 1 + E2) N (A'.card : ℝ)
    (mul_nonneg hkR.le hw) (by linarith) hn0 hcard (fun P hP => (hr1 P hP).1) hG1 hG2
  have hquad : (A'.card : ℝ) ≤ (E2 + 2 * E1 + (N - ((p : ℝ) + 1))) +
      Real.sqrt (2 * (k : ℝ) * ((p : ℝ) + 1 + E1)) := by
    have ha0 : 0 ≤ 2 * (k : ℝ) * ((p : ℝ) + 1 + E1) := mul_nonneg (by linarith) hw
    have hE0 : 0 ≤ E2 + 2 * E1 + (N - ((p : ℝ) + 1)) := by linarith
    rcases eq_or_lt_of_le hn0 with h0 | hpos
    · rw [← h0]
      exact add_nonneg hE0 (Real.sqrt_nonneg _)
    · refine quad_bound2 hn0 ha0 hE0 ?_
      generalize (A'.card : ℝ) = n at key hpos ⊢
      have key' : n * n ^ 2 ≤ n * (2 * ((k : ℝ) * ((p : ℝ) + 1 + E1)) +
          (n - 1) * ((p : ℝ) + 1 + E2) - 2 * (n * ((p : ℝ) + 1 - E1)) + n * N) := by
        have e1 : n * (2 * ((k : ℝ) * ((p : ℝ) + 1 + E1)) +
            (n - 1) * ((p : ℝ) + 1 + E2) - 2 * (n * ((p : ℝ) + 1 - E1)) + n * N) =
            n * (2 * ((k : ℝ) * ((p : ℝ) + 1 + E1)) + (n - 1) * ((p : ℝ) + 1 + E2)) -
              2 * n * (n * ((p : ℝ) + 1 - E1)) + n ^ 2 * N := by ring
        rw [e1]
        exact key
      have key'' := le_of_mul_le_mul_left key' hpos
      nlinarith [key'']
  have hsplit : (zerosOn Γ Ψ).card =
      A'.card + ((zerosOn Γ Ψ).filter (fun P => ¬ GoodPt Ψ P)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hbadc := card_notGood_le hRes Ψ hΨ (by omega) hαp Γ hΓ.y_inj
  have h9 : (((zerosOn Γ Ψ).filter (fun P => ¬ GoodPt Ψ P)).card : ℝ) ≤
      2 * (degX Ψ : ℝ) * Ψ.natDegree := by exact_mod_cast hbadc
  have h10 : ((zerosOn Γ Ψ).card : ℝ) =
      (A'.card : ℝ) + (((zerosOn Γ Ψ).filter (fun P => ¬ GoodPt Ψ P)).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

end LXC

end

end IndexK
