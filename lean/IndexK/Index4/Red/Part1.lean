/-
Auxiliary lemmas for the first part of the proof of Proposition 23 (`PropTwoRed`):
zeros of products, of polynomials in one variable, the factorization `Q = H(x) G(y) Ψ`,
and the "line case" (a primitive curve of bidegree `(1, v)` with many points of `Γ`).
-/
import IndexK.Index4.Defs
import IndexK.Inc.Part1
import IndexK.PropS
import IndexK.Struct.Part2
import IndexK.Final.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Red

noncomputable section

variable {F : Type*} [Field F]

lemma mem_zerosOn {S : Finset (F × F)} {Q : F[X][Y]} {P : F × F} :
    P ∈ zerosOn S Q ↔ P ∈ S ∧ Q.evalEval P.1 P.2 = 0 := by
  unfold zerosOn
  exact Finset.mem_filter

lemma zerosOn_mul_le (S : Finset (F × F)) (P Q : F[X][Y]) :
    (zerosOn S (P * Q)).card ≤ (zerosOn S P).card + (zerosOn S Q).card := by
  have hsub : zerosOn S (P * Q) ⊆ zerosOn S P ∪ zerosOn S Q := by
    intro T hT
    unfold zerosOn at hT ⊢
    rw [Finset.mem_filter, evalEval_mul] at hT
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases mul_eq_zero.1 hT.2 with h | h
    · exact Or.inl ⟨hT.1, h⟩
    · exact Or.inr ⟨hT.1, h⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma degX_mapC (g : F[X]) : degX (g.map C) = 0 := by
  unfold degX
  rw [Bivariate.swap_map_C, natDegree_C]

lemma degX_C (r : F[X]) : degX (C r : F[X][Y]) = r.natDegree := by
  unfold degX
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]

lemma mapC_ne_zero {g : F[X]} (hg : g ≠ 0) : (g.map C : F[X][Y]) ≠ 0 :=
  (Polynomial.map_ne_zero_iff C_injective).2 hg

lemma card_zeros_mapC {g : F[X]} (hg : g ≠ 0) (S : Finset (F × F)) (hS : YInj S) :
    (zerosOn S (g.map C)).card ≤ g.natDegree := by
  have h := PS.card_zerosOn_of_degX_zero (mapC_ne_zero hg) (degX_mapC g) S hS
  rwa [natDegree_map_eq_of_injective C_injective] at h

lemma card_zeros_C {r : F[X]} (hr : r ≠ 0) (S : Finset (F × F)) (hS : XInj S) :
    (zerosOn S (C r : F[X][Y])).card ≤ r.natDegree := by
  have h1 : (zerosOn S (C r : F[X][Y])).card ≤ r.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun P => P.1) ?_ ?_
    · intro P hP
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      rw [evalEval_C] at h2
      exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hr).2 h2))
    · intro P hP Q hQ h
      exact hS P (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).1 Q
        (Finset.mem_filter.1 (Finset.mem_coe.1 hQ)).1 h
  exact h1.trans ((Multiset.toFinset_card_le _).trans (card_roots' r))

/-- A non-zero polynomial of `y`-degree `0` vanishes on at most `deg_x` points of a set with
distinct `x`-coordinates. -/
lemma card_zeros_natDegree_zero {R : F[X][Y]} (hR : R ≠ 0) (h0 : R.natDegree = 0)
    (S : Finset (F × F)) (hS : XInj S) : (zerosOn S R).card ≤ degX R := by
  have hC := eq_C_of_natDegree_eq_zero h0
  have hc : R.coeff 0 ≠ 0 := fun h => hR (by rw [hC, h, C_0])
  have h1 := card_zeros_C hc S hS
  rw [← hC] at h1
  exact h1.trans (Fin.natDegree_coeff_le_degX R 0)

lemma natDegree_phi_le (A B : F[X]) : (phi A B).natDegree ≤ max A.natDegree B.natDegree := by
  unfold phi
  exact (natDegree_add_le _ _).trans
    (max_le_max natDegree_map_le ((natDegree_C_mul_le _ _).trans natDegree_map_le))

/-- `Q = H(x) G(y) Ψ` with `Ψ` primitive in both directions. -/
lemma factor (Q : F[X][Y]) (hQ : Q ≠ 0) :
    ∃ (H G : F[X]) (Ψ : F[X][Y]), H ≠ 0 ∧ G ≠ 0 ∧ Ψ ≠ 0 ∧ Ψ.IsPrimitive ∧
      (swap Ψ).IsPrimitive ∧ Q = C H * (G.map C * Ψ) := by
  have h1 : Q = C Q.content * Q.primPart := Q.eq_C_content_mul_primPart
  have h2 : swap Q.primPart =
      C (swap Q.primPart).content * (swap Q.primPart).primPart :=
    (swap Q.primPart).eq_C_content_mul_primPart
  have h3 : Q.primPart =
      ((swap Q.primPart).content).map C * swap ((swap Q.primPart).primPart) := by
    have h := congrArg swap h2
    rwa [Bivariate.swap_swap_apply, map_mul, Bivariate.swap_C] at h
  have hH : Q.content ≠ 0 := fun h => hQ (content_eq_zero_iff.1 h)
  have hP : Q.primPart ≠ 0 := Q.primPart_ne_zero
  have hsP : swap Q.primPart ≠ 0 := St.swap_ne_zero hP
  refine ⟨Q.content, (swap Q.primPart).content, swap ((swap Q.primPart).primPart), hH,
    fun h => hsP (content_eq_zero_iff.1 h), St.swap_ne_zero (primPart_ne_zero _), ?_, ?_, ?_⟩
  · exact isPrimitive_of_dvd Q.isPrimitive_primPart (Dvd.intro_left _ h3.symm)
  · rw [Bivariate.swap_swap_apply]
    exact isPrimitive_primPart _
  · rw [← h3]
    exact h1

/-- A primitive curve of bidegree `(1, v)`, `1 ≤ v ≤ a + 1`, with at least `3e + 1` points of `Γ`
is a line containing `Γ` (Lemma 21 and the last statement of Lemma 24). -/
lemma lineCase (p e : ℕ) [Fact p.Prime] (hA12 : LemmaA12 p e) (hA3 : LemmaA3 p e)
    (hE : LemmaE p 4 e) (hBr : LemmaBridge (ZMod p)) (hp : p = 4 * e + 1) (he : 4 ≤ e)
    (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ) (A B : (ZMod p)[X]) (v : ℕ)
    (hPr : Prim A B v) (hv1 : 1 ≤ v) (hv : v ≤ e / 2 + 1)
    (hz : 3 * e + 1 ≤ (zerosOn Γ (phi A B)).card) : InLine Γ := by
  have h12 := hA12 hp he Γ hΓ A B v hPr
  rcases Nat.lt_or_ge v 3 with h3 | h3
  swap
  · have := h12.1 h3 hv
    omega
  rcases Nat.lt_or_ge v 2 with h2 | h2
  swap
  · have := h12.2 (by omega)
    omega
  have hv1' : v = 1 := by omega
  subst hv1'
  rcases hBr.1 A B hPr with ⟨a, b, c, ha, hb, hab⟩ | ⟨x₀, y₀, D, m, hD, hm, hab⟩
  · by_contra hnl
    have hnot : ¬ ∀ P ∈ Γ, OnLine a b c P := fun h => hnl ⟨a, b, c, Or.inl ha, h⟩
    have h1 := (hE (by norm_num) hp Γ hΓ).2 a b c (Or.inl ha) hnot
    have h2 : zerosOn Γ (phi A B) = Γ.filter (fun P => OnLine a b c P) := by
      ext P
      rw [mem_zerosOn, Finset.mem_filter, hab]
      exact Iff.rfl
    have h3 : (Γ.filter (fun P => OnLine a b c P)).card +
        (Γ.filter (fun P => ¬ OnLine a b c P)).card = Γ.card := by
      convert Finset.card_filter_add_card_filter_not (s := Γ) (fun P => OnLine a b c P)
    rw [h2] at hz
    have h4 := hΓ.card
    omega
  · have h1 := hA3 hp (by omega) Γ hΓ x₀ y₀ D hD
    have h2 : zerosOn Γ (phi A B) = Γ.filter (fun P => OnHyp x₀ y₀ D P) := by
      ext P
      rw [mem_zerosOn, Finset.mem_filter, hab]
      unfold OnHyp
      rw [mul_eq_zero, sub_eq_zero]
      exact and_congr_right fun _ => ⟨fun h => h.resolve_left hm, Or.inr⟩
    rw [h2] at hz
    omega

end

end Red
end IndexK
