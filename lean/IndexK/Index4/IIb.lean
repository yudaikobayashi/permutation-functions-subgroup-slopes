/-
Case II-b of the proof of Proposition 23 (`PropTwoIIb`): `Ψ = Φ₁ Φ₂` over `F_p`.
-/
import IndexK.Index4.IIb.Part1
import IndexK.PropS.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace IIb

noncomputable section

variable {F : Type*} [Field F]

/-! ## Counting -/

theorem card_or {α : Type*} (s : Finset α) (q r : α → Prop) :
    (s.filter (fun x => q x ∨ r x)).card =
      (s.filter q).card + (s.filter (fun x => ¬ q x ∧ r x)).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun x _ h1 h2 => h2.1 h1)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  tauto

theorem card_or_not {α : Type*} (s : Finset α) (q r : α → Prop) :
    s.card = (s.filter (fun x => q x ∨ r x)).card +
      (s.filter (fun x => ¬ q x ∧ ¬ r x)).card := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun x _ h1 h2 => h1.elim h2.1 h2.2)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  tauto

theorem zerosOn_mul (Γ : Finset (F × F)) (Φ₁ Φ₂ : F[X][Y]) :
    zerosOn Γ (Φ₁ * Φ₂) =
      Γ.filter (fun P => Φ₁.evalEval P.1 P.2 = 0 ∨ Φ₂.evalEval P.1 P.2 = 0) := by
  unfold zerosOn
  exact Finset.filter_congr fun P _ => by rw [evalEval_mul, mul_eq_zero]

theorem zerosOn_eq_filter {Γ : Finset (F × F)} {Q : F[X][Y]} {q : F × F → Prop}
    (h : ∀ P : F × F, Q.evalEval P.1 P.2 = 0 ↔ q P) : zerosOn Γ Q = Γ.filter q := by
  unfold zerosOn
  exact Finset.filter_congr fun P _ => h P

/-! ## Consequences of Lemma 19 -/

theorem hLT_subset (hF : LemmaF F) {S Γ : Finset (F × F)} (h : S ⊆ Γ) (A B : ℕ) :
    hLT S A B ≤ hLT Γ A B := by
  have h1 := (hF S (Γ \ S) Finset.disjoint_sdiff (PolLT F A B)).1
  rw [Finset.union_sdiff_of_subset h] at h1
  exact le_trans (Nat.le_add_right _ _) h1

theorem split (hF : LemmaF F) {S T : Finset (F × F)} (hd : Disjoint S T) (Φ : F[X][Y])
    (hS : ∀ P ∈ S, Φ.evalEval P.1 P.2 = 0) (hT : ∀ P ∈ T, Φ.evalEval P.1 P.2 ≠ 0)
    {A₀ B₀ A₁ B₁ : ℕ} (hm : ∀ Q ∈ PolLT F A₀ B₀, Φ * Q ∈ PolLT F A₁ B₁) :
    hLT S A₁ B₁ + hLT T A₀ B₀ ≤ hLT (S ∪ T) A₁ B₁ := by
  obtain ⟨h1, h2⟩ := hF S T hd (PolLT F A₁ B₁)
  have h3 := h2 Φ hS hT (PolLT F A₀ B₀) hm
  exact le_trans (Nat.add_le_add_left h3 _) h1

theorem one_le_hLT {T : Finset (F × F)} (hT : T.Nonempty) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    1 ≤ hLT T A B := by
  by_contra h
  have h0 : Module.finrank F ((PolLT F A B).map (evalMap T)) = 0 := by
    unfold hLT at h
    exact Nat.lt_one_iff.1 (not_le.1 h)
  rw [Submodule.finrank_eq_zero] at h0
  have h1 : (1 : F[X][Y]) ∈ PolLT F A B := by
    rw [St.mem_PolLT' one_ne_zero, degX, map_one, natDegree_one]
    exact ⟨hB, hA⟩
  have h2 : evalMap T 1 ∈ (PolLT F A B).map (evalMap T) := Submodule.mem_map_of_mem h1
  rw [h0, Submodule.mem_bot] at h2
  obtain ⟨P, hP⟩ := hT
  have h3 : (1 : F[X][Y]).evalEval P.1 P.2 = 0 := congrFun h2 ⟨P, hP⟩
  rw [evalEval_one] at h3
  exact one_ne_zero h3

/-! ## The contradiction when neither curve is a line with more than `e` points -/

theorem core (hF : LemmaF F) (hC1 : LemmaC1 F) {e a b : ℕ} (hab : a + b = e) (ha2 : 2 ≤ a)
    (hba : b ≤ a + 1) {Γ : Finset (F × F)} (hy : YInj Γ) (hpc : Γ.card = 4 * e + 1)
    (hbox : hLT Γ (a + 1) (b + 1) ≤ 2 * e)
    {A₁ B₁ A₂ B₂ : F[X]} {v₁ v₂ : ℕ} (P1 : Prim A₁ B₁ v₁) (P2 : Prim A₂ B₂ v₂)
    (h2 : 1 ≤ v₂) (h12 : v₂ ≤ v₁) (hw : v₁ + v₂ ≤ b)
    (hn1 : (zerosOn Γ (phi A₁ B₁)).card ≤ 2 * e + 2 ∧
      (v₁ = 1 → (zerosOn Γ (phi A₁ B₁)).card ≤ 2 * e))
    (hn2 : (zerosOn Γ (phi A₂ B₂)).card ≤ 2 * e + 2 ∧
      (v₂ = 1 → (zerosOn Γ (phi A₂ B₂)).card ≤ 2 * e))
    (hcard : 4 * e + 1 + (v₁ + v₂) ≤ (zerosOn Γ (phi A₁ B₁ * phi A₂ B₂)).card + b) :
    False := by
  obtain ⟨hn1a, hn1b⟩ := hn1
  obtain ⟨hn2a, hn2b⟩ := hn2
  generalize hΦ1 : phi A₁ B₁ = Φ₁ at hn1a hn1b hcard
  generalize hΦ2 : phi A₂ B₂ = Φ₂ at hn2a hn2b hcard
  generalize hS : zerosOn Γ Φ₁ = S at hn1a hn1b
  generalize hT : Γ.filter (fun P => ¬ Φ₁.evalEval P.1 P.2 = 0 ∧ Φ₂.evalEval P.1 P.2 = 0) = T
  have hST : Disjoint S T := by
    rw [← hS, ← hT]
    exact Finset.disjoint_filter.2 fun x _ h1 h2 => h2.1 h1
  have hz : (zerosOn Γ (Φ₁ * Φ₂)).card = S.card + T.card := by
    rw [zerosOn_mul, ← hS, ← hT]
    exact card_or _ _ _
  have hTn : T.card ≤ (zerosOn Γ Φ₂).card := by
    rw [← hT]
    refine Finset.card_le_card fun P hP => ?_
    rw [Finset.mem_filter] at hP
    exact Finset.mem_filter.2 ⟨hP.1, hP.2.2⟩
  have hSv : ∀ P ∈ S, Φ₁.evalEval P.1 P.2 = 0 := fun P hP => by
    rw [← hS] at hP
    exact (Finset.mem_filter.1 hP).2
  have hTv1 : ∀ P ∈ T, Φ₁.evalEval P.1 P.2 ≠ 0 := fun P hP => by
    rw [← hT] at hP
    exact (Finset.mem_filter.1 hP).2.1
  have hTv2 : ∀ P ∈ T, Φ₂.evalEval P.1 P.2 = 0 := fun P hP => by
    rw [← hT] at hP
    exact (Finset.mem_filter.1 hP).2.2
  have hSsub : S ⊆ Γ := by rw [← hS]; exact Finset.filter_subset _ _
  have hTsub : T ⊆ Γ := by rw [← hT]; exact Finset.filter_subset _ _
  have yS : YInj S := fun P hP Q hQ => hy P (hSsub hP) Q (hSsub hQ)
  have yT : YInj T := fun P hP Q hQ => hy P (hTsub hP) Q (hTsub hQ)
  have h1 : 1 ≤ v₁ := le_trans h2 h12
  have c1 := (hC1 A₁ B₁ v₁ P1 h1 S yS (by rw [hΦ1]; exact hSv) a b (by omega)).1
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  by_cases hv : v₁ = 1
  · have hv2 : v₂ = 1 := by omega
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    generalize hT1 : Γ.filter (fun P => ¬ Φ₁.evalEval P.1 P.2 = 0) = T1
    generalize hT0 : Γ.filter
      (fun P => ¬ Φ₁.evalEval P.1 P.2 = 0 ∧ ¬ Φ₂.evalEval P.1 P.2 = 0) = T0
    have hU : S ∪ T1 = Γ := by
      rw [← hS, ← hT1]
      exact Finset.filter_union_filter_not_eq _ _
    have s1 := split hF (S := S) (T := T1)
      (by rw [← hS, ← hT1]; exact Finset.disjoint_filter.2 fun x _ h1 h2 => h2 h1) Φ₁ hSv
      (fun P hP => by rw [← hT1] at hP; exact (Finset.mem_filter.1 hP).2)
      (A₀ := a' + 1) (B₀ := b' + 1) (A₁ := a' + 1 + 1) (B₁ := b' + 1 + 1)
      (fun Q hQ => by
        rw [← hΦ1]
        exact phi_mul_mem (v := 1) (by rw [P1.2.2, hv]) le_rfl le_rfl hQ)
    rw [hU] at s1
    have s2 := split hF (S := T) (T := T0)
      (by rw [← hT, ← hT0]; exact Finset.disjoint_filter.2 fun x _ h1 h2 => h2.2 h1.2) Φ₂ hTv2
      (fun P hP => by rw [← hT0] at hP; exact (Finset.mem_filter.1 hP).2.2)
      (A₀ := a') (B₀ := b') (A₁ := a' + 1) (B₁ := b' + 1)
      (fun Q hQ => by
        rw [← hΦ2]
        exact phi_mul_mem (v := 1) (by rw [P2.2.2, hv2]) le_rfl le_rfl hQ)
    have s3 : hLT (T ∪ T0) (a' + 1) (b' + 1) ≤ hLT T1 (a' + 1) (b' + 1) := by
      refine hLT_subset hF ?_ _ _
      rw [← hT, ← hT0, ← hT1]
      intro P hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hP
      rw [Finset.mem_filter]
      rcases hP with hP | hP
      · exact ⟨hP.1, hP.2.1⟩
      · exact ⟨hP.1, hP.2.1⟩
    have c2 := (hC1 A₂ B₂ v₂ P2 h2 T yT (by rw [hΦ2]; exact hTv2) a' b' (by omega)).1
    rw [hv] at c1
    rw [hv2] at c2
    have hn1' := hn1b hv
    have hn2' := hn2b hv2
    have hT0e : T0 = ∅ := by
      by_contra hne
      have h3 := one_le_hLT (Finset.nonempty_of_ne_empty hne) (A := a') (B := b')
        (by omega) (by omega)
      omega
    have hG : Γ.card = (zerosOn Γ (Φ₁ * Φ₂)).card + T0.card := by
      rw [zerosOn_mul, ← hT0]
      exact card_or_not _ _ _
    rw [hT0e, Finset.card_empty] at hG
    omega
  · have s1 := split hF hST Φ₁ hSv hTv1
      (A₀ := a' + 1) (B₀ := b - v₁ + 1) (A₁ := a' + 1 + 1) (B₁ := b + 1)
      (fun Q hQ => by
        rw [← hΦ1]
        exact phi_mul_mem (v := v₁) (le_of_eq P1.2.2) le_rfl (by omega) hQ)
    have s3 : hLT (S ∪ T) (a' + 1 + 1) (b + 1) ≤ hLT Γ (a' + 1 + 1) (b + 1) :=
      hLT_subset hF (Finset.union_subset hSsub hTsub) _ _
    have c2 := (hC1 A₂ B₂ v₂ P2 h2 T yT (by rw [hΦ2]; exact hTv2) a' (b - v₁) (by omega)).1
    have m1 : (a' + 1) * 2 ≤ (a' + 1) * v₁ := Nat.mul_le_mul_left _ (by omega)
    have m2 : a' * 1 ≤ a' * v₂ := Nat.mul_le_mul_left _ h2
    generalize (a' + 1) * v₁ = M1 at c1 m1
    generalize a' * v₂ = M2 at c2 m2
    omega

/-! ## The bound on `|Γ ∩ Z(Φ)|`, or the conclusion -/

theorem bound {p e : ℕ} [Fact p.Prime] (hBr : LemmaBridge (ZMod p)) (hA12 : LemmaA12 p e)
    (hA3 : LemmaA3 p e) (hB : LemmaB p e) (hp : p = 4 * e + 1) (he : 4 ≤ e)
    {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (hbox : Box e Γ) (hnl : ¬ InLine Γ)
    {A B : (ZMod p)[X]} {v : ℕ} (hP : Prim A B v) (h1 : 1 ≤ v) (hv : v ≤ e / 2 + 1) :
    TwoConcl e Γ ∨ ((zerosOn Γ (phi A B)).card ≤ 2 * e + 2 ∧
      (v = 1 → (zerosOn Γ (phi A B)).card ≤ 2 * e)) := by
  by_cases hv1 : v = 1
  · subst hv1
    rcases hBr.1 A B hP with ⟨a, b, c, ha, hb, hev⟩ | ⟨x₀, y₀, D, m, hD, hm, hev⟩
    · have hz : zerosOn Γ (phi A B) = Γ.filter (fun P => OnLine a b c P) :=
        zerosOn_eq_filter fun P => by simp only [hev, OnLine]
      by_cases hn : e + 1 ≤ (Γ.filter (fun P => OnLine a b c P)).card
      · exact Or.inl ⟨a, b, c, Or.inl ha, hn,
          hB hp he Γ hΓ hbox a b c (Or.inl ha) hn (fun h => hnl ⟨a, b, c, Or.inl ha, h⟩)⟩
      · rw [← hz] at hn
        exact Or.inr ⟨by omega, fun _ => by omega⟩
    · have hz : zerosOn Γ (phi A B) = Γ.filter (fun P => OnHyp x₀ y₀ D P) :=
        zerosOn_eq_filter fun P => by
          simp only [hev, OnHyp, mul_eq_zero, sub_eq_zero, hm, false_or]
      have h3 := hA3 hp (by omega) Γ hΓ x₀ y₀ D hD
      rw [← hz] at h3
      exact Or.inr ⟨by omega, fun _ => h3⟩
  · have h3 := hA12 hp he Γ hΓ A B v hP
    by_cases hv2 : v = 2
    · exact Or.inr ⟨h3.2 hv2, fun h => absurd h hv1⟩
    · have h4 := h3.1 (by omega) hv
      exact Or.inr ⟨by omega, fun h => absurd h hv1⟩

end

/-- Proposition 23, case II-b. -/
theorem propTwoIIb (p e : ℕ) [Fact p.Prime] (hF : LemmaF (ZMod p)) (hC1 : LemmaC1 (ZMod p))
    (hBr : LemmaBridge (ZMod p)) (hA12 : LemmaA12 p e) (hA3 : LemmaA3 p e) (hB : LemmaB p e)
    (hE : LemmaE p 4 e) : PropTwoIIb p e := by
  intro hp he Γ hΓ hbox hnl Ψ hirr hdx hw hwb hprim hsprim hcard
  obtain ⟨A₁, B₁, A₂, B₂, v₁, v₂, P1, P2, h1, h2, hv, hΨ⟩ := factor hirr hdx hw hprim hsprim
  rw [← hv] at hcard hwb
  rw [hΨ] at hcard
  have hcard' : 4 * e + 1 + (v₁ + v₂) ≤ (zerosOn Γ (phi A₁ B₁ * phi A₂ B₂)).card + (e - e / 2) := by
    omega
  rcases bound hBr hA12 hA3 hB hp he hΓ hbox hnl P1 h1 (by omega) with h | hn1
  · exact h
  rcases bound hBr hA12 hA3 hB hp he hΓ hbox hnl P2 h2 (by omega) with h | hn2
  · exact h
  have hpc : Γ.card = 4 * e + 1 := by rw [hΓ.card, hp]
  rcases le_total v₂ v₁ with h12 | h12
  · exact (core hF hC1 (a := e / 2) (b := e - e / 2) (by omega) (by omega) (by omega)
      hΓ.y_inj hpc hbox P1 P2 h2 h12 hwb hn1 hn2 hcard').elim
  · rw [mul_comm (phi A₁ B₁), add_comm v₁ v₂] at hcard'
    rw [add_comm] at hwb
    exact (core hF hC1 (a := e / 2) (b := e - e / 2) (by omega) (by omega) (by omega)
      hΓ.y_inj hpc hbox P2 P1 h1 h12 hwb hn2 hn1 hcard').elim

end IIb
end IndexK

#print axioms IndexK.IIb.propTwoIIb
