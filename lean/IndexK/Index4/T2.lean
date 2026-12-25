/-
Lemma 26 of the paper (a line and a hyperbola), `lem:T2`, §7.5.
-/
import IndexK.Index4.Defs
import IndexK.Square

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace T2

variable {p : ℕ} [Fact p.Prime]

/-- A fibre of the `e`-th power map has at most `e` elements. -/
theorem card_fibre_le (e : ℕ) (he : 0 < e) (t : ZMod p) :
    (Finset.univ.filter (fun u : ZMod p => u ^ e = t)).card ≤ e := by
  have h : Finset.univ.filter (fun u : ZMod p => u ^ e = t) ⊆
      (Polynomial.nthRoots e t).toFinset := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots he]
    exact hu.2
  exact (Finset.card_le_card h).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots e t))

/-- The sum of `u^j` over a fibre of the `e`-th power map vanishes if `ω^j ≠ 1` for some
`ω` with `ω^e = 1`. -/
theorem sum_fibre (e : ℕ) (he : 0 < e) (ω : ZMod p) (hω : ω ^ e = 1) (t : ZMod p) (j : ℕ)
    (hj : ω ^ j ≠ 1) :
    ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ e = t), u ^ j = 0 := by
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne'] at hω
    exact zero_ne_one hω
  have h1 : ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ e = t), u ^ j =
      ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ e = t), (ω * u) ^ j := by
    refine Finset.sum_nbij' (fun u => ω⁻¹ * u) (fun u => ω * u) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, inv_pow, hω, inv_one, one_mul]
      exact hu.2
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, hω, one_mul]
      exact hu.2
    · intro u _
      show ω * (ω⁻¹ * u) = u
      rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul]
    · intro u _
      show ω⁻¹ * (ω * u) = u
      rw [← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
    · intro u _
      show u ^ j = (ω * (ω⁻¹ * u)) ^ j
      rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul]
  have h2 : ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ e = t), (ω * u) ^ j =
      ω ^ j * ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ e = t), u ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_pow _ _ _
  rw [h2] at h1
  have h3 : (1 - ω ^ j) *
      ∑ u ∈ Finset.univ.filter (fun u : ZMod p => u ^ e = t), u ^ j = 0 := by
    linear_combination h1
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hj))

/-- A set of `2e` elements contained in the union of two fibres of the `e`-th power map has
vanishing `j`-th power sum. -/
theorem sum_two_fibres (e : ℕ) (he : 0 < e) (ω : ZMod p) (hω : ω ^ e = 1) (j : ℕ)
    (hj : ω ^ j ≠ 1) (V : Finset (ZMod p)) (hV : V.card = 2 * e) (t t' : ZMod p)
    (hsub : ∀ u ∈ V, u ^ e = t ∨ u ^ e = t') : ∑ u ∈ V, u ^ j = 0 := by
  have hsub' : V ⊆ Finset.univ.filter (fun u : ZMod p => u ^ e = t) ∪
      Finset.univ.filter (fun u : ZMod p => u ^ e = t') := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hsub u hu with h | h
    · exact Or.inl ⟨Finset.mem_univ _, h⟩
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have c1 := card_fibre_le (p := p) e he t
  have c2 := card_fibre_le (p := p) e he t'
  have hne : t ≠ t' := by
    intro h
    rw [h, Finset.union_self] at hsub'
    have := Finset.card_le_card hsub'
    omega
  have hcu := Finset.card_union_le (Finset.univ.filter (fun u : ZMod p => u ^ e = t))
    (Finset.univ.filter (fun u : ZMod p => u ^ e = t'))
  have hEq : V = Finset.univ.filter (fun u : ZMod p => u ^ e = t) ∪
      Finset.univ.filter (fun u : ZMod p => u ^ e = t') :=
    Finset.eq_of_subset_of_card_le hsub' (by omega)
  have hdis : Disjoint (Finset.univ.filter (fun u : ZMod p => u ^ e = t))
      (Finset.univ.filter (fun u : ZMod p => u ^ e = t')) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hEq, Finset.sum_union hdis, sum_fibre e he ω hω t j hj, sum_fibre e he ω hω t' j hj,
    add_zero]

/-- **Lemma 26** of the paper. -/
theorem lemmaT2 (p e : ℕ) [Fact p.Prime] (hSq : LemmaSquare p 4 e) (hE : LemmaE p 4 e)
    (hA3 : LemmaA3 p e) (hStar : Star p e) : LemmaT2 p e := by
  intro hp he Γ hΓ a b c hab x₀ y₀ D hD hcov
  by_contra hnot
  have hpp : p.Prime := Fact.out
  obtain ⟨ΓL, hΓL⟩ : ∃ S, S = Γ.filter (fun P => OnLine a b c P) := ⟨_, rfl⟩
  obtain ⟨ΓN, hΓN⟩ : ∃ S, S = Γ.filter (fun P => ¬ OnLine a b c P) := ⟨_, rfl⟩
  obtain ⟨ΓH, hΓH⟩ : ∃ S, S = Γ.filter (fun P => OnHyp x₀ y₀ D P) := ⟨_, rfl⟩
  have mL : ∀ P, P ∈ ΓL ↔ P ∈ Γ ∧ OnLine a b c P := by
    intro P; rw [hΓL, Finset.mem_filter]
  have mN : ∀ P, P ∈ ΓN ↔ P ∈ Γ ∧ ¬ OnLine a b c P := by
    intro P; rw [hΓN, Finset.mem_filter]
  have mH : ∀ P, P ∈ ΓH ↔ P ∈ Γ ∧ OnHyp x₀ y₀ D P := by
    intro P; rw [hΓH, Finset.mem_filter]
  have hN1 : 2 * e ≤ ΓN.card := by
    rw [hΓN]; exact (hE (by norm_num) hp Γ hΓ).2 a b c hab hnot
  have hH1 : ΓH.card ≤ 2 * e := by
    rw [hΓH]; exact hA3 hp (by omega) Γ hΓ x₀ y₀ D hD
  have hsub : ΓN ⊆ ΓH := by
    intro P hP
    rw [mN] at hP
    rw [mH]
    exact ⟨hP.1, (hcov P hP.1).resolve_left hP.2⟩
  have hNH : ΓN = ΓH := Finset.eq_of_subset_of_card_le hsub (hH1.trans hN1)
  have hHc : ΓH.card = 2 * e := le_antisymm hH1 (hNH ▸ hN1)
  have hLN : ΓL.card + ΓN.card = p := by
    rw [hΓL, hΓN]
    exact (Finset.card_filter_add_card_filter_not _).trans hΓ.card
  have hLc : ΓL.card = 2 * e + 1 := by
    rw [hNH] at hLN; omega
  have hsplit : ∀ f : ZMod p × ZMod p → ZMod p,
      ∑ P ∈ Γ, f P = ∑ P ∈ ΓL, f P + ∑ P ∈ ΓH, f P := by
    intro f
    rw [← hNH, hΓL, hΓN]
    exact (Finset.sum_filter_add_sum_filter_not Γ (fun P => OnLine a b c P) f).symm
  -- `b ≠ 0`
  have hb : b ≠ 0 := by
    intro hb0
    have ha : a ≠ 0 := hab.resolve_right (not_not.2 hb0)
    have h1 : ΓL.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro P hP Q hQ
      rw [mL] at hP hQ
      have e1 : a * P.1 + b * P.2 + c = 0 := hP.2
      have e2 : a * Q.1 + b * Q.2 + c = 0 := hQ.2
      rw [hb0] at e1 e2
      have e3 : a * (P.1 - Q.1) = 0 := by linear_combination e1 - e2
      have e4 : P.1 = Q.1 := sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left ha)
      exact hΓ.x_inj P hP.1 Q hQ.1 e4
    omega
  -- power sums over `Γ`
  have hXinj : Set.InjOn (fun P : ZMod p × ZMod p => P.1 - x₀) Γ := by
    intro P hP Q hQ h
    have h' : P.1 - x₀ = Q.1 - x₀ := h
    exact hΓ.x_inj P hP Q hQ (sub_left_injective h')
  have hX : ∀ j, j ≤ 2 → ∑ P ∈ Γ, (P.1 - x₀) ^ j = 0 := by
    intro j hj
    exact Sq.sum_pow_of_injOn Γ hΓ.card (fun P => P.1 - x₀) hXinj j (by omega)
  have s11 := hSq (by norm_num) hp Γ hΓ 1 (by omega) 1 (by omega)
  have s10 := hSq (by norm_num) hp Γ hΓ 1 (by omega) 0 (by omega)
  have s01 := hSq (by norm_num) hp Γ hΓ 0 (by omega) 1 (by omega)
  have s00 := hSq (by norm_num) hp Γ hΓ 0 (by omega) 0 (by omega)
  have hXY : ∑ P ∈ Γ, (P.1 - x₀) * (P.2 - y₀) = 0 := by
    have hexp : ∀ P : ZMod p × ZMod p, (P.1 - x₀) * (P.2 - y₀) =
        P.1 ^ 1 * P.2 ^ 1 - y₀ * (P.1 ^ 1 * P.2 ^ 0) - x₀ * (P.1 ^ 0 * P.2 ^ 1) +
          x₀ * y₀ * (P.1 ^ 0 * P.2 ^ 0) := by
      intro P; ring
    rw [Finset.sum_congr rfl (fun P _ => hexp P), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, s11, s10, s01, s00]
    ring
  -- the set `V` of the `x - x₀` on the hyperbola
  have hXinjH : Set.InjOn (fun P : ZMod p × ZMod p => P.1 - x₀) ΓH := by
    intro P hP Q hQ h
    exact hXinj ((mH P).1 (Finset.mem_coe.1 hP)).1 ((mH Q).1 (Finset.mem_coe.1 hQ)).1 h
  obtain ⟨V, hVdef⟩ : ∃ V, V = ΓH.image (fun P : ZMod p × ZMod p => P.1 - x₀) := ⟨_, rfl⟩
  have hVc : V.card = 2 * e := by
    rw [hVdef, Finset.card_image_of_injOn hXinjH, hHc]
  have hV0 : (0 : ZMod p) ∉ V := by
    intro h
    rw [hVdef, Finset.mem_image] at h
    obtain ⟨P, hP, h0⟩ := h
    have e1 : (P.1 - x₀) * (P.2 - y₀) = D := ((mH P).1 hP).2
    have h0' : P.1 - x₀ = 0 := h0
    rw [h0', zero_mul] at e1
    exact hD e1.symm
  have hpair : ∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → (u * u') ^ e ≠ (-D) ^ e := by
    intro u hu u' hu' hne heq
    rw [hVdef, Finset.mem_image] at hu hu'
    obtain ⟨P, hP, rfl⟩ := hu
    obtain ⟨Q, hQ, rfl⟩ := hu'
    have hPQ : P ≠ Q := by
      intro h; exact hne (by rw [h])
    have e1 : (P.1 - x₀) * (P.2 - y₀) = D := ((mH P).1 hP).2
    have e2 : (Q.1 - x₀) * (Q.2 - y₀) = D := ((mH Q).1 hQ).2
    have hu0 : P.1 - x₀ ≠ 0 := by
      intro h; rw [h, zero_mul] at e1; exact hD e1.symm
    have hu0' : Q.1 - x₀ ≠ 0 := by
      intro h; rw [h, zero_mul] at e2; exact hD e2.symm
    have hm : (P.1 - x₀) * (Q.1 - x₀) ≠ 0 := mul_ne_zero hu0 hu0'
    have hc : (-D / ((P.1 - x₀) * (Q.1 - x₀))) ^ e = 1 := by
      rw [div_pow, ← heq]
      exact div_self (pow_ne_zero _ hm)
    refine hΓ.slope P ((mH P).1 hP).1 Q ((mH Q).1 hQ).1 hPQ _ hc ?_
    have key : (Q.2 - P.2) * ((P.1 - x₀) * (Q.1 - x₀)) = -D * (Q.1 - P.1) := by
      linear_combination (P.1 - x₀) * e2 - (Q.1 - x₀) * e1
    rw [div_mul_eq_mul_div, eq_div_iff hm]
    exact key
  obtain ⟨ω, hω, hωd⟩ := Sq.exists_root (p := p) 4 e (by norm_num) hp
  have hω1 : ω ^ 1 ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) (hωd 1 h)
    omega
  have hω2 : ω ^ 2 ≠ 1 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) (hωd 2 h)
    omega
  have hVsum : ∀ j, ω ^ j ≠ 1 → ∑ u ∈ V, u ^ j = 0 := by
    intro j hj
    rcases hStar hp V hV0 (-D) (neg_ne_zero.2 hD) hpair with ⟨w, hw⟩ | ⟨w, w', hw⟩
    · exfalso
      have h1 : (V.filter (fun u => u ^ e = w ^ e)).card +
          (V.filter (fun u => ¬ u ^ e = w ^ e)).card = V.card :=
        Finset.card_filter_add_card_filter_not _
      have h2 : (V.filter (fun u => u ^ e = w ^ e)).card ≤ e :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ V))).trans
          (card_fibre_le (p := p) e (by omega) (w ^ e))
      have h3 : (V.filter (fun u => ¬ u ^ e = w ^ e)).card ≤ 2 := hw
      omega
    · exact sum_two_fibres e (by omega) ω hω j hj V hVc (w ^ e) (w' ^ e) hw
  have hHsum : ∀ j, ω ^ j ≠ 1 → ∑ P ∈ ΓH, (P.1 - x₀) ^ j = 0 := by
    intro j hj
    have h := hVsum j hj
    rw [hVdef, Finset.sum_image hXinjH] at h
    exact h
  have hLsum : ∀ j, j ≤ 2 → ω ^ j ≠ 1 → ∑ P ∈ ΓL, (P.1 - x₀) ^ j = 0 := by
    intro j hj2 hj
    have h := hsplit (fun P => (P.1 - x₀) ^ j)
    rw [hX j hj2, hHsum j hj, add_zero] at h
    exact h.symm
  -- the sum of `(x - x₀)(y - y₀)` over the line
  have hL : b * ∑ P ∈ ΓL, (P.1 - x₀) * (P.2 - y₀) = 0 := by
    have h1 : b * ∑ P ∈ ΓL, (P.1 - x₀) * (P.2 - y₀) =
        ∑ P ∈ ΓL, (-a * (P.1 - x₀) ^ 2 - (c + a * x₀ + b * y₀) * (P.1 - x₀) ^ 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      have e1 : a * P.1 + b * P.2 + c = 0 := ((mL P).1 hP).2
      linear_combination (P.1 - x₀) * e1
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hLsum 2 le_rfl hω2, hLsum 1 (by norm_num) hω1]
    ring
  have hH : ∑ P ∈ ΓH, (P.1 - x₀) * (P.2 - y₀) = (2 * e : ℕ) * D := by
    rw [Finset.sum_congr rfl (fun P hP => ((mH P).1 hP).2), Finset.sum_const, hHc,
      nsmul_eq_mul]
  have htot := hsplit (fun P => (P.1 - x₀) * (P.2 - y₀))
  rw [hXY, hH] at htot
  have hfin : b * (((2 * e : ℕ) : ZMod p) * D) = 0 := by
    linear_combination -b * htot - hL
  have h2e : ((2 * e : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  exact mul_ne_zero hb (mul_ne_zero h2e hD) hfin

end T2
end IndexK

#print axioms IndexK.T2.lemmaT2
