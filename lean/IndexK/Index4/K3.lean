/-
Proposition 28 of the paper (index three): if `3 ∣ p - 1` and `f - c id` is a permutation for
all `c ∈ C ∪ {0}`, then `f` is affine.
-/
import IndexK.Index4.Defs
import IndexK.Inc.Part1
import IndexK.PropS.Part1
import IndexK.Struct.Part2
import IndexK.Final.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace K3

noncomputable section

section general

variable {F : Type*} [Field F]

/-- A non-zero polynomial in `y` vanishing at the `y`-coordinates of `S`. -/
lemma card_le_natDegree (g : F[X]) (hg : g ≠ 0) (S : Finset (F × F)) (hy : YInj S)
    (h : ∀ P ∈ S, g.eval P.2 = 0) : S.card ≤ g.natDegree := by
  have h1 : (S.image Prod.snd).card = S.card :=
    Finset.card_image_of_injOn (fun P hP Q hQ hPQ => hy P hP Q hQ hPQ)
  rw [← h1]
  apply Polynomial.card_le_degree_of_subset_roots
  intro y hy'
  rw [Finset.mem_val, Finset.mem_image] at hy'
  obtain ⟨P, hP, rfl⟩ := hy'
  exact (mem_roots hg).2 (h P hP)

lemma evalEval_mapC (G : F[X]) (x y : F) : (G.map C).evalEval x y = G.eval y := by
  have h : G.map (C : F →+* F[X]) = phi G 0 := by simp [phi]
  rw [h, evalEval_phi]
  simp

lemma phi_mem (A B : F[X]) (v : ℕ) (hA : A.natDegree ≤ v) (hB : B.natDegree ≤ v) :
    phi A B ∈ PolLT F 2 (v + 1) := by
  rw [IncP.mem_PolLT]
  have hc : ∀ j, (phi A B).coeff j = C (A.coeff j) + X * C (B.coeff j) := by
    intro j
    rw [phi, coeff_add, coeff_C_mul, coeff_map, coeff_map]
  constructor
  · intro j hj
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  · intro j k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [hc]
    change (C (A.coeff j) + X * C (B.coeff j)).coeff (m + 1 + 1) = 0
    rw [coeff_add, coeff_X_mul, coeff_C_succ, coeff_C_succ, add_zero]

/-- A non-zero polynomial of `Pol_{1,e}` vanishing on more than `e` points with distinct
`y`-coordinates has degree one in `x`. -/
lemma degX_ne_zero (Q : F[X][Y]) (hQ0 : Q ≠ 0) (e : ℕ) (hQm : Q ∈ PolLT F 2 (e + 1))
    (S : Finset (F × F)) (hy : YInj S) (hz : ∀ P ∈ S, Q.evalEval P.1 P.2 = 0)
    (hc : e < S.card) : degX Q ≠ 0 := by
  intro hd
  obtain ⟨g, hs⟩ : ∃ g, swap Q = C g :=
    ⟨_, eq_C_of_natDegree_eq_zero (hd : (swap Q).natDegree = 0)⟩
  have hg : g ≠ 0 := by
    intro h
    rw [h, C_0] at hs
    exact St.swap_ne_zero hQ0 hs
  have hgd : g.natDegree ≤ e := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have h1 : ((swap Q).coeff 0).coeff j = (Q.coeff j).coeff 0 := St.coeff_coeff_swap Q 0 j
    rw [hs, coeff_C_zero] at h1
    rw [h1, (IncP.mem_PolLT.1 hQm).1 j (by omega), coeff_zero]
  have h2 := card_le_natDegree g hg S hy (fun P hP => by
    have h := hz P hP
    rw [← PS.evalEval_swap, hs] at h
    simpa [evalEval] using h)
  omega

lemma eval_deg_one (A : F[X]) (hA : A.natDegree ≤ 1) (y : F) :
    A.eval y = A.coeff 1 * y + A.coeff 0 := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA]
  simp

end general

variable {p : ℕ} [Fact p.Prime]

lemma all_y {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hP : PropP p e Γ) (y0 : ZMod p) :
    ∃ P ∈ Γ, P.2 = y0 := by
  have h1 : Γ.image Prod.snd = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_image_of_injOn (fun P hP' Q hQ hPQ => hP.y_inj P hP' Q hQ hPQ), hP.card,
      ZMod.card])
  have h2 : y0 ∈ Γ.image Prod.snd := by rw [h1]; exact Finset.mem_univ _
  obtain ⟨P, hPΓ, h⟩ := Finset.mem_image.1 h2
  exact ⟨P, hPΓ, h⟩

/-- Proposition 28 for point sets: a set with property (P), `p = 3e + 1`, lies on a
non-vertical line. -/
theorem core (e : ℕ) (hpe : p = 3 * e + 1) (he : 2 ≤ e) (hDual : LemmaDual p 3 e)
    (hE : LemmaE p 3 e) (hInc : LemmaInc (ZMod p)) (hC1 : LemmaC1 (ZMod p))
    (hFac : LemmaFac1 (ZMod p)) (Γ : Finset (ZMod p × ZMod p)) (hP : PropP p e Γ) :
    ∃ b0 a1 a0 : ZMod p, b0 ≠ 0 ∧ ∀ P ∈ Γ, b0 * P.1 + a1 * P.2 + a0 = 0 := by
  have hD := hDual le_rfl hpe Γ hP
  have hE' := (hE le_rfl hpe Γ hP).1
  have hrow : ∀ B, B ≤ p → hLT Γ 1 B = B := by
    intro B hB
    have h : hLT Γ 1 B = min Γ.card B := (hInc Γ hP.x_inj B 0).2.2.2 hP.y_inj
    rw [h, hP.card]
    exact min_eq_right hB
  have hcol : hLT Γ e 1 = e := by
    have h : hLT (swapSet Γ) 1 e = min (swapSet Γ).card e :=
      (hInc (swapSet Γ) (PS.XInj_swapSet hP.y_inj) e 0).2.2.2 (PS.YInj_swapSet hP.x_inj)
    rw [PS.hLT_swapSet, PS.card_swapSet, hP.card] at h
    rw [h]
    exact min_eq_right (by omega)
  have e1 : e - 1 + 1 = e := by omega
  have e2 : e - e + 1 = 1 := by omega
  -- a non-zero polynomial of `I_{1,e}`
  have h1 : hLT Γ 2 (e + 1) + hLT Γ e 1 ≤ p := by
    have h := hD 1 (by omega) e le_rfl
    rw [e1, e2] at h
    exact h
  rw [hcol] at h1
  have hne : ILT Γ 2 (e + 1) ≠ ⊥ := PS.ILT_ne_bot_of_hLT_lt Γ 2 (e + 1) (by omega)
  obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [IncP.mem_ILT] at hQ
  obtain ⟨hQm, hQz⟩ := hQ
  have hdx : degX Q ≠ 0 :=
    degX_ne_zero Q hQ0 e hQm Γ hP.y_inj hQz (by rw [hP.card]; omega)
  obtain ⟨G, A, B, v, hG, hPr, hQe, hGv⟩ := hFac e Q hQm hdx
  obtain ⟨hB0, hcop, hv⟩ := hPr
  have hAv : A.natDegree ≤ v := hv ▸ le_max_left _ _
  have hBv : B.natDegree ≤ v := hv ▸ le_max_right _ _
  have hev : ∀ x y, Q.evalEval x y = G.eval y * (A.eval y + x * B.eval y) := by
    intro x y
    rw [hQe, evalEval_mul, evalEval_mapC, evalEval_phi]
  have hΦm : phi A B ∈ PolLT (ZMod p) (1 + 1) (v + 1) := phi_mem A B v hAv hBv
  -- `Γ ⊆ Z(Φ)`
  have hz : ∀ P ∈ Γ, (phi A B).evalEval P.1 P.2 = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨P0, hP0, hP0n⟩ := hcon
    have hnon : (nonzerosOn Γ (phi A B)).Nonempty :=
      ⟨P0, by simp only [nonzerosOn, Finset.mem_filter]; exact ⟨hP0, hP0n⟩⟩
    have h2 := (hE' 1 (by omega) v (by omega) (phi A B) hΦm).2 hnon
    have h3 : (nonzerosOn Γ (phi A B)).card ≤ G.natDegree := by
      apply card_le_natDegree G hG
      · intro P hP1 R hR h
        simp only [nonzerosOn, Finset.mem_filter] at hP1 hR
        exact hP.y_inj P hP1.1 R hR.1 h
      · intro P hP1
        simp only [nonzerosOn, Finset.mem_filter] at hP1
        have h4 := hQz P hP1.1
        rw [hev] at h4
        rcases mul_eq_zero.1 h4 with h | h
        · exact h
        · exact absurd (by rw [evalEval_phi]; exact h) hP1.2
    omega
  -- `v ≤ 1`
  have hv1 : v ≤ 1 := by
    by_contra hv2
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have h4 := (hC1 A B (w + 1) ⟨hB0, hcop, hv⟩ (by omega) Γ hP.y_inj hz e w le_rfl).1
    have h5 := hD e le_rfl w (by omega)
    rw [e2, hrow (e - w + 1) (by omega), h4, hP.card] at h5
    have h6 : e * 2 ≤ e * (w + 1) := Nat.mul_le_mul_left e (by omega)
    obtain ⟨M, hM⟩ : ∃ M, M = e * (w + 1) := ⟨_, rfl⟩
    rw [← hM] at h5 h6
    rcases le_total p (M + w + 1) with h | h
    · rw [min_eq_left h] at h5
      omega
    · rw [min_eq_right h] at h5
      omega
  -- the line
  have hA1 : A.natDegree ≤ 1 := hAv.trans hv1
  have hB1 : B.natDegree ≤ 1 := hBv.trans hv1
  have hb1 : B.coeff 1 = 0 := by
    by_contra hb
    have hy0 : B.coeff 1 * (-(B.coeff 0) / B.coeff 1) = -(B.coeff 0) := by field_simp
    have hBy : B.eval (-(B.coeff 0) / B.coeff 1) = 0 := by
      rw [eval_deg_one B hB1, hy0]
      ring
    obtain ⟨P, hPΓ, hPy⟩ := all_y hP (-(B.coeff 0) / B.coeff 1)
    have h7 := hz P hPΓ
    rw [evalEval_phi, hPy, hBy, mul_zero, add_zero] at h7
    obtain ⟨u, w, huw⟩ := hcop
    have h8 := congrArg (eval (-(B.coeff 0) / B.coeff 1)) huw
    rw [eval_add, eval_mul, eval_mul, h7, hBy, mul_zero, mul_zero, add_zero, eval_one] at h8
    exact zero_ne_one h8
  refine ⟨B.coeff 0, A.coeff 1, A.coeff 0, ?_, ?_⟩
  · intro h0
    apply hB0
    rw [eq_X_add_C_of_natDegree_le_one hB1, hb1, h0]
    simp
  · intro P hPΓ
    have h9 := hz P hPΓ
    rw [evalEval_phi, eval_deg_one A hA1, eval_deg_one B hB1, hb1] at h9
    linear_combination h9

/-- **Proposition 28** (index three). -/
theorem propK3 (p : ℕ) [Fact p.Prime] (hDual : ∀ e, LemmaDual p 3 e) (hE : ∀ e, LemmaE p 3 e)
    (hInc : LemmaInc (ZMod p)) (hC1 : LemmaC1 (ZMod p)) (hFac : LemmaFac1 (ZMod p)) :
    IndexStmt p 3 := by
  intro hdiv f hf
  have hpr : p.Prime := Fact.out
  have hp2 := hpr.two_le
  obtain ⟨e, he⟩ := hdiv
  have hpe : p = 3 * e + 1 := by omega
  have hee : (p - 1) / 3 = e := by omega
  rw [hee] at hf
  have he2 : 2 ≤ e := by
    by_contra h
    have h01 : e = 0 ∨ e = 1 := by omega
    rw [hpe] at hpr
    rcases h01 with h0 | h0 <;> rw [h0] at hpr <;> norm_num at hpr
  have hP := IndexK.Fin.graph_propP e f hf
  obtain ⟨b0, a1, a0, hb0, hl⟩ :=
    core e hpe he2 (hDual e) (hE e) hInc hC1 hFac (IndexK.Fin.graph f) hP
  by_contra hna
  exact IndexK.Fin.graph_not_line hna b0 a1 a0 (Or.inl hb0) hl

end

end K3
end IndexK

#print axioms IndexK.K3.propK3
