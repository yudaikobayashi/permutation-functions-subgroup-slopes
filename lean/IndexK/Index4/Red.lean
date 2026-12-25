/-
Proposition 23 of the paper, first part of the proof (up to equation (7.2)): `PropTwoRed`.
-/
import IndexK.Index4.Red.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Red

noncomputable section

lemma zerosOn_eq_self {F : Type*} [Field F] {S : Finset (F × F)} {Q : F[X][Y]}
    (h : ∀ P ∈ S, Q.evalEval P.1 P.2 = 0) : zerosOn S Q = S := by
  unfold zerosOn
  exact Finset.filter_true_of_mem h

theorem propTwoRed (p e : ℕ) [Fact p.Prime] (hInc : LemmaInc (ZMod p)) (hA12 : LemmaA12 p e)
    (hA3 : LemmaA3 p e) (hE : LemmaE p 4 e) (hFac : LemmaFac1 (ZMod p))
    (hBr : LemmaBridge (ZMod p)) : PropTwoRed p e := by
  intro hp he Γ hΓ hBox hNL
  unfold Box at hBox
  have hcard := hΓ.card
  -- `c(i) ≥ 1` for `i ≤ a`
  have hstrict : ∀ i, i ≤ e / 2 →
      hLT Γ i (e - e / 2 + 1) + 1 ≤ hLT Γ (i + 1) (e - e / 2 + 1) := by
    intro i hi
    have hm := PS.hLT_mono Γ (Nat.le_add_right i 1) (le_refl (e - e / 2 + 1))
    have hm2 := PS.hLT_mono Γ (show i + 1 ≤ e / 2 + 1 by omega) (le_refl (e - e / 2 + 1))
    rcases Nat.lt_or_ge (hLT Γ i (e - e / 2 + 1)) (hLT Γ (i + 1) (e - e / 2 + 1)) with h | h
    · omega
    · have heq : hLT Γ (i + 1) (e - e / 2 + 1) = hLT Γ i (e - e / 2 + 1) := le_antisymm h hm
      have h5 := (hInc Γ hΓ.x_inj (e - e / 2 + 1) i).2.2.1 (by omega) heq
      omega
  have hgrow : ∀ j, 3 + j ≤ e / 2 + 1 →
      hLT Γ 3 (e - e / 2 + 1) + j ≤ hLT Γ (3 + j) (e - e / 2 + 1) := by
    intro j
    induction j with
    | zero => intro _; exact le_refl _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstrict (3 + j) (by omega)
      rw [show 3 + (j + 1) = 3 + j + 1 from rfl]
      omega
  -- `I_{2,b} ≠ 0`
  have hI : ILT Γ 3 (e - e / 2 + 1) ≠ ⊥ := by
    intro h0
    have h1 := PS.le_hLT_of_ILT_eq_bot Γ 3 (e - e / 2 + 1) h0
    have h2 := hgrow (e / 2 - 2) (by omega)
    have h3 : 3 + (e / 2 - 2) = e / 2 + 1 := by omega
    rw [h3] at h2
    omega
  obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  rw [IncP.mem_ILT] at hQ
  obtain ⟨hQP, hQv⟩ := hQ
  rw [St.mem_PolLT' hQ0] at hQP
  obtain ⟨hQy, hQx⟩ := hQP
  obtain ⟨H, G, Ψ, hH0, hG0, hΨ0, hΨp, hΨsp, hfac⟩ := factor Q hQ0
  have hGC0 : (G.map C : (ZMod p)[X][Y]) ≠ 0 := mapC_ne_zero hG0
  have hCH0 : (C H : (ZMod p)[X][Y]) ≠ 0 := C_ne_zero.2 hH0
  have hGΨ0 : G.map C * Ψ ≠ 0 := mul_ne_zero hGC0 hΨ0
  have hdy : Q.natDegree = G.natDegree + Ψ.natDegree := by
    rw [hfac, natDegree_mul hCH0 hGΨ0, natDegree_C, zero_add, natDegree_mul hGC0 hΨ0,
      natDegree_map_eq_of_injective C_injective]
  have hdx : degX Q = H.natDegree + degX Ψ := by
    rw [hfac, St.degX_mul hCH0 hGΨ0, degX_C, St.degX_mul hGC0 hΨ0, degX_mapC, zero_add]
  have hzQ : zerosOn Γ Q = Γ := zerosOn_eq_self hQv
  have hz : p ≤ H.natDegree + G.natDegree + (zerosOn Γ Ψ).card := by
    have h1 := zerosOn_mul_le Γ (C H) (G.map C * Ψ)
    have h2 := zerosOn_mul_le Γ (G.map C) Ψ
    have h3 := card_zeros_C hH0 Γ hΓ.x_inj
    have h4 := card_zeros_mapC hG0 Γ hΓ.y_inj
    rw [← hfac, hzQ, hcard] at h1
    omega
  have hcase : degX Ψ = 0 ∨ degX Ψ = 1 ∨ degX Ψ = 2 := by omega
  rcases hcase with h0 | h1 | h2
  · exfalso
    have h5 := PS.card_zerosOn_of_degX_zero hΨ0 h0 Γ hΓ.y_inj
    omega
  · exfalso
    have hmem : Ψ ∈ PolLT (ZMod p) 2 (Ψ.natDegree + 1) :=
      (St.mem_PolLT' hΨ0).2 ⟨Nat.lt_succ_self _, by omega⟩
    obtain ⟨G', A, B, v, hG'0, hPr, hΨeq, hdeg⟩ := hFac Ψ.natDegree Ψ hmem (by omega)
    have hφ0 : phi A B ≠ 0 := fun h => hΨ0 (by rw [hΨeq, h, mul_zero])
    have hzΨ : (zerosOn Γ Ψ).card ≤ G'.natDegree + (zerosOn Γ (phi A B)).card := by
      have h1' := zerosOn_mul_le Γ (G'.map C) (phi A B)
      have h2' := card_zeros_mapC hG'0 Γ hΓ.y_inj
      rw [← hΨeq] at h1'
      omega
    have hφx : degX (phi A B) = 1 := by
      have h6 := St.degX_mul (mapC_ne_zero hG'0) hφ0
      rw [← hΨeq, degX_mapC, zero_add] at h6
      omega
    rcases Nat.eq_zero_or_pos v with hv0 | hvpos
    · have hmax : max A.natDegree B.natDegree = v := hPr.2.2
      have hφy : (phi A B).natDegree = 0 := by
        have h7 := natDegree_phi_le A B
        rw [hmax, hv0] at h7
        omega
      have h8 := card_zeros_natDegree_zero hφ0 hφy Γ hΓ.x_inj
      omega
    · exact hNL (lineCase p e hA12 hA3 hE hBr hp he Γ hΓ A B v hPr hvpos (by omega) (by omega))
  · refine ⟨Ψ, h2, ?_, by omega, hΨp, hΨsp, by omega⟩
    by_contra hw
    have hw0 : Ψ.natDegree = 0 := by omega
    have h9 := card_zeros_natDegree_zero hΨ0 hw0 Γ hΓ.x_inj
    omega

end

end Red
end IndexK

#print axioms IndexK.Red.propTwoRed
