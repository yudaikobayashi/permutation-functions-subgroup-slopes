/-
Lemma 12 (hyperbolas) of the paper: `|Γ ∩ H| < (4k² + 4k) √p` for a hyperbola
`H : (x - x₀)(y - y₀) = D`, `D ≠ 0`, from Lemma 8 (`LemmaW`).

Parts: `LemmaH/Char.lean` (characters, indicator identity, character sums of products of
linear factors), `LemmaH/Comb.lean` (counting, orders of zeros and poles),
`LemmaH/Size.lean` (the sets `W_P`), `LemmaH/Arith.lean` (final real inequalities),
this file (geometry and assembly).
-/
import IndexK.LemmaH.Size
import IndexK.LemmaH.Arith

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemH

/-! ### Geometry -/

variable {p : ℕ} [Fact p.Prime]

lemma exists_snd {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (y : ZMod p) :
    ∃ P ∈ Γ, P.2 = y := by
  have hinj : Set.InjOn Prod.snd (Γ : Set (ZMod p × ZMod p)) := fun P hP Q hQ h =>
    hΓ.y_inj P (Finset.mem_coe.mp hP) Q (Finset.mem_coe.mp hQ) h
  have hc : (Γ.image Prod.snd).card = Fintype.card (ZMod p) := by
    rw [Finset.card_image_of_injOn hinj, hΓ.card, ZMod.card]
  have hu : Γ.image Prod.snd = Finset.univ := Finset.eq_univ_of_card _ hc
  have hy : y ∈ Γ.image Prod.snd := by
    rw [hu]
    exact Finset.mem_univ y
  obtain ⟨P, hP, h⟩ := Finset.mem_image.mp hy
  exact ⟨P, hP, h⟩

lemma card_H_le {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (D : ZMod p)
    (hD : D ≠ 0) (N : Finset (ZMod p × ZMod p))
    (hN : ∀ P, P ∈ N ↔ P ∈ Γ ∧ P.1 * P.2 = D) : (N.card : ℝ) ≤ (p : ℝ) - 1 := by
  have hinj : Set.InjOn Prod.fst (N : Set (ZMod p × ZMod p)) := fun P hP Q hQ h =>
    hΓ.x_inj P ((hN P).mp (Finset.mem_coe.mp hP)).1 Q ((hN Q).mp (Finset.mem_coe.mp hQ)).1 h
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_pred
  intro h0
  obtain ⟨P, hP, h⟩ := Finset.mem_image.mp h0
  have h1 := ((hN P).mp hP).2
  rw [h, zero_mul] at h1
  exact hD h1.symm

/-- Lemma 12 for the hyperbola `x y = D`. -/
theorem lemmaH0 (hW : LemmaW p) {k e : ℕ} (hk2 : 2 ≤ k) (hp : p = k * e + 1)
    (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ) (D : ZMod p) (hD : D ≠ 0) :
    (((Γ.filter (fun P => P.1 * P.2 = D)).card : ℝ) <
      (4 * (k : ℝ) ^ 2 + 4 * k) * Real.sqrt p) := by
  obtain ⟨N, hNdef⟩ : ∃ N : Finset (ZMod p × ZMod p),
      N = Γ.filter (fun P => P.1 * P.2 = D) := ⟨_, rfl⟩
  have hNmem : ∀ P, P ∈ N ↔ P ∈ Γ ∧ P.1 * P.2 = D := by
    intro P
    rw [hNdef, Finset.mem_filter]
  rw [← hNdef]
  have hpR : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt p := ⟨_, rfl⟩
  rw [← hs] at hpR hs0 ⊢
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hnle := card_H_le hΓ D hD N hNmem
  rcases le_or_gt s (4 * (k : ℝ) ^ 2 + 4 * k) with hsmall | hbig
  · have h1 : s * s ≤ (4 * (k : ℝ) ^ 2 + 4 * k) * s := mul_le_mul_of_nonneg_right hsmall hs0
    linarith
  obtain ⟨ω, hω⟩ := exists_omega hp
  have he := e_pos hp
  have hk : 0 < k := by omega
  have hp5 : 5 ≤ p := by
    by_contra h
    have h1 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h2 : (24 : ℝ) < s := by nlinarith
    nlinarith
  obtain ⟨J, hJdef⟩ : ∃ J : Finset (ZMod p × ZMod p),
      J = Γ.filter (fun P : ZMod p × ZMod p => P.1 * P.2 ≠ D ∧ P ≠ (0, 0)) := ⟨_, rfl⟩
  have hJmem : ∀ P, P ∈ J ↔ P ∈ Γ ∧ P.1 * P.2 ≠ D ∧ P ≠ (0, 0) := by
    intro P
    rw [hJdef, Finset.mem_filter]
  obtain ⟨Uc, hUdef⟩ : ∃ Uc : Finset (ZMod p),
      Uc = Finset.univ.filter
        (fun u : ZMod p => u ≠ 0 ∧ ((D / u, u) : ZMod p × ZMod p) ∉ Γ) := ⟨_, rfl⟩
  have hUmem : ∀ u, u ∈ Uc ↔ u ≠ 0 ∧ ((D / u, u) : ZMod p × ZMod p) ∉ Γ := by
    intro u
    rw [hUdef, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  -- `W_P ⊆ U^c`
  have hsub : ∀ P ∈ J, Wset e D P.2 P.1 ⊆ Uc := by
    intro P hP u hu
    obtain ⟨hPΓ, hPD, hP0⟩ := (hJmem P).mp hP
    obtain ⟨⟨hu0, hua, hub⟩, hR⟩ := (mem_Wset_iff he).mp hu
    refine (hUmem u).mpr ⟨hu0, fun hQ => ?_⟩
    have hden := den_ne hD hub
    have hne : P ≠ (D / u, u) := by
      intro h
      apply hPD
      rw [h]
      exact div_mul_cancel₀ D hu0
    refine hΓ.slope P hPΓ _ hQ hne (Rf D P.2 P.1 u) hR ?_
    show u - P.2 = Rf D P.2 P.1 u * (D / u - P.1)
    have h1 : D / u - P.1 = (D - P.1 * u) / u := by
      rw [sub_div, mul_div_cancel_right₀ _ hu0]
    rw [Rf, h1, ← mul_div_assoc, div_mul_cancel₀ _ hden, mul_div_cancel_left₀ _ hu0]
  -- `|U^c| ≤ j'`
  have hU : Uc.card ≤ J.card := by
    have h1 : Uc ⊆ J.image Prod.snd := by
      intro u hu
      obtain ⟨hu0, huΓ⟩ := (hUmem u).mp hu
      obtain ⟨P, hP, hPu⟩ := exists_snd hΓ u
      refine Finset.mem_image.mpr ⟨P, (hJmem P).mpr ⟨hP, ?_, ?_⟩, hPu⟩
      · intro h
        apply huΓ
        have h1 : P.1 = D / u := by
          rw [← h, hPu, mul_div_cancel_right₀ _ hu0]
        have h2 : P = (D / u, u) := Prod.ext h1 hPu
        rw [← h2]
        exact hP
      · intro h
        apply hu0
        rw [← hPu, h]
    exact (Finset.card_le_card h1).trans Finset.card_image_le
  -- `n + j' ≤ p`
  have hnJ : N.card + J.card ≤ p := by
    have hdisj : Disjoint N J :=
      Finset.disjoint_left.mpr (fun P h1 h2 => ((hJmem P).mp h2).2.1 ((hNmem P).mp h1).2)
    have hsubU : N ∪ J ⊆ Γ :=
      Finset.union_subset (fun P h => ((hNmem P).mp h).1) (fun P h => ((hJmem P).mp h).1)
    have h1 := Finset.card_le_card hsubU
    rw [Finset.card_union_of_disjoint hdisj, hΓ.card] at h1
    exact h1
  -- `j' ≥ 1`
  have hJ1 : 1 ≤ J.card := by
    by_contra hcon
    have hJe : J = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall : ∀ P ∈ Γ, P.2 ≠ 0 → P.1 * P.2 = D := by
      intro P hP h2
      by_contra h
      have h3 : P ∈ J := (hJmem P).mpr ⟨hP, h, fun h0 => h2 (by rw [h0])⟩
      rw [hJe] at h3
      exact absurd h3 (Finset.notMem_empty _)
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      have h2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h1)
      omega
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h
      have h1 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      have h2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).mp h1)
      omega
    obtain ⟨u, hu0, hu2⟩ : ∃ u : ZMod p, u ≠ 0 ∧ u * u ≠ -D := by
      by_cases h1 : (1 : ZMod p) * 1 = -D
      · refine ⟨2, h2ne, ?_⟩
        intro h
        apply h3ne
        linear_combination h - h1
      · exact ⟨1, one_ne_zero, h1⟩
    obtain ⟨v, hv⟩ : ∃ v : ZMod p, v = -D / u := ⟨_, rfl⟩
    have hv0 : v ≠ 0 := by
      rw [hv]
      exact div_ne_zero (neg_ne_zero.mpr hD) hu0
    have hvu : v * u = -D := by
      rw [hv]
      exact div_mul_cancel₀ _ hu0
    have hvne : v ≠ u := by
      intro h
      apply hu2
      rw [← hvu, h]
    obtain ⟨Pu, hPu, hPu2⟩ := exists_snd hΓ u
    obtain ⟨Pv, hPv, hPv2⟩ := exists_snd hΓ v
    have e1 : Pu.1 * u = D := by
      have h := hall Pu hPu (by rw [hPu2]; exact hu0)
      rwa [hPu2] at h
    have e2 : Pv.1 * v = D := by
      have h := hall Pv hPv (by rw [hPv2]; exact hv0)
      rwa [hPv2] at h
    have f1 : Pu.1 = -v := by
      apply mul_right_cancel₀ hu0
      rw [e1]
      linear_combination hvu
    have f2 : Pv.1 = -u := by
      apply mul_right_cancel₀ hv0
      rw [e2]
      linear_combination hvu
    have hne : Pu ≠ Pv := by
      intro h
      apply hvne
      rw [← hPv2, ← hPu2, h]
    refine hΓ.slope Pu hPu Pv hPv hne 1 (one_pow e) ?_
    rw [hPv2, hPu2, f2, f1]
    ring
  -- the bounds for `W_P` and `W_P ∩ W_{P'}`
  obtain ⟨ki, hkidef⟩ : ∃ ki : ℝ, ki = (k : ℝ)⁻¹ := ⟨_, rfl⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hki : (k : ℝ) * ki = 1 := by
    rw [hkidef]
    exact mul_inv_cancel₀ hkpos.ne'
  have hki0 : 0 ≤ ki := by
    rw [hkidef]
    exact inv_nonneg.mpr hkpos.le
  have hki2 : (k : ℝ) ^ 2 * ki ^ 2 = 1 := by
    linear_combination ((k : ℝ) * ki + 1) * hki
  have hki20 : 0 ≤ ki ^ 2 := sq_nonneg ki
  have hw0 : ∀ P ∈ J, ((p : ℝ) - 3 - 2 * k * s) * ki ≤ ((Wset e D P.2 P.1).card : ℝ) := by
    intro P hP
    obtain ⟨hPΓ, hPD, hP0⟩ := (hJmem P).mp hP
    have hb := W_card_bounds (e := e) hW hk2 hp ω hω hD (a := P.2) (b := P.1)
      (by rwa [mul_comm]) (fun h => hP0 (Prod.ext h.2 h.1))
    rw [← hs] at hb
    apply le_of_scaled hki hki0
    nlinarith [hb.1, hs0]
  have hw1 : ∀ P ∈ J, ((Wset e D P.2 P.1).card : ℝ) ≤ ((p : ℝ) + 1 + 2 * k * s) * ki := by
    intro P hP
    obtain ⟨hPΓ, hPD, hP0⟩ := (hJmem P).mp hP
    have hb := W_card_bounds (e := e) hW hk2 hp ω hω hD (a := P.2) (b := P.1)
      (by rwa [mul_comm]) (fun h => hP0 (Prod.ext h.2 h.1))
    rw [← hs] at hb
    apply ge_of_scaled hki hki0
    nlinarith [hb.2, hs0]
  have hI : ∀ P ∈ J, ∀ P' ∈ J, P' ≠ P → P' ≠ (D / P.2, D / P.1) →
      ((Wset e D P.2 P.1 ∩ Wset e D P'.2 P'.1).card : ℝ) ≤
        ((p : ℝ) + 4 * (k : ℝ) ^ 2 * s) * ki ^ 2 := by
    intro P hP P' hP' hne hnp
    obtain ⟨hPΓ, hPD, hP0⟩ := (hJmem P).mp hP
    obtain ⟨hPΓ', hPD', hP0'⟩ := (hJmem P').mp hP'
    have ha : P.2 ≠ P'.2 := fun h => hne (hΓ.y_inj P hPΓ P' hPΓ' h).symm
    have hb : P.1 ≠ P'.1 := fun h => hne (hΓ.x_inj P hPΓ P' hPΓ' h).symm
    have hbad : ¬ (P'.2 = D / P.1 ∧ P'.1 = D / P.2) := fun h => hnp (Prod.ext h.2 h.1)
    have hab : P.2 * P.1 ≠ D := by rwa [mul_comm]
    have hab' : P'.2 * P'.1 ≠ D := by rwa [mul_comm]
    have hbd := WW_card_bound (e := e) hW hk2 hp ω hω hD hab hab' ha hb
      (fun h => hP0 (Prod.ext h.2 h.1)) (fun h => hP0' (Prod.ext h.2 h.1)) hbad
    rw [← hs] at hbd
    apply ge_of_scaled hki2 hki20
    nlinarith [hbd, hs0, sq_nonneg (k : ℝ)]
  obtain ⟨hw0nn, hI1⟩ := side_arith (k : ℝ) s (p : ℝ) ki hkR hbig hpR hki hki0
  have hcount := counting J Uc (fun P => Wset e D P.2 P.1) (fun P => (D / P.2, D / P.1))
    (((p : ℝ) - 3 - 2 * k * s) * ki) (((p : ℝ) + 1 + 2 * k * s) * ki)
    (((p : ℝ) + 4 * (k : ℝ) ^ 2 * s) * ki ^ 2) hsub hw0 hw1 hI hI1 hw0nn hU hJ1
  have hnjR : (N.card : ℝ) + (J.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnJ
  exact final_arith (k : ℝ) s (p : ℝ) ki (N.card : ℝ) (J.card : ℝ) hkR hbig hpR hki
    (Nat.cast_nonneg _) hnjR hcount

/-! ### Translation -/

/-- The translation `(x, y) ↦ (x - x₀, y - y₀)`. -/
def shift (x₀ y₀ : ZMod p) (P : ZMod p × ZMod p) : ZMod p × ZMod p := (P.1 - x₀, P.2 - y₀)

lemma shift_inj (x₀ y₀ : ZMod p) : Function.Injective (shift x₀ y₀) := by
  intro P Q h
  simp only [shift, Prod.mk.injEq, sub_left_inj] at h
  exact Prod.ext h.1 h.2

/-- Property (P) is invariant under translations. -/
lemma propP_shift {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (x₀ y₀ : ZMod p) :
    PropP p e (Γ.image (shift x₀ y₀)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (shift_inj x₀ y₀)]
    exact hΓ.card
  · intro P' hP' Q' hQ' h
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    have h' : P.1 - x₀ = Q.1 - x₀ := h
    rw [hΓ.x_inj P hP Q hQ (sub_left_inj.mp h')]
  · intro P' hP' Q' hQ' h
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    have h' : P.2 - y₀ = Q.2 - y₀ := h
    rw [hΓ.y_inj P hP Q hQ (sub_left_inj.mp h')]
  · intro P' hP' Q' hQ' hne c hc
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    have hne' : P ≠ Q := fun h => hne (by rw [h])
    intro heq
    apply hΓ.slope P hP Q hQ hne' c hc
    have heq' : (Q.2 - y₀) - (P.2 - y₀) = c * ((Q.1 - x₀) - (P.1 - x₀)) := heq
    linear_combination heq'

end LemH

/-- **Lemma 12 (hyperbolas)**, from Lemma 8. -/
theorem lemmaH (p k e : ℕ) [Fact p.Prime] (hW : LemmaW p) : LemmaH p k e := by
  intro hk2 hp Γ hΓ x₀ y₀ D hD
  have hΓ' := LemH.propP_shift hΓ x₀ y₀
  have h := LemH.lemmaH0 hW hk2 hp _ hΓ' D hD
  have hset : (Γ.image (LemH.shift x₀ y₀)).filter (fun P => P.1 * P.2 = D) =
      (Γ.filter (fun P => (P.1 - x₀) * (P.2 - y₀) = D)).image (LemH.shift x₀ y₀) := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨P, hP, rfl⟩, h⟩
      exact ⟨P, ⟨hP, h⟩, rfl⟩
    · rintro ⟨P, ⟨hP, h⟩, rfl⟩
      exact ⟨⟨P, hP, rfl⟩, h⟩
  rw [hset, Finset.card_image_of_injective _ (LemH.shift_inj x₀ y₀)] at h
  exact h

#print axioms lemmaH

end IndexK
