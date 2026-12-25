/-
Proof of Theorem 1 from the lemmas, part 1: lists, the graph of `f`, exchange of coordinates,
curves of bidegree (1,1).
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Fin

noncomputable section

/-! ## Lists of natural numbers -/

section lists

variable {α : Type*}

lemma list_le_sum (g : α → ℕ) : ∀ (T : List α), ∀ x ∈ T, g x ≤ (T.map g).sum
  | [], x, hx => by simp at hx
  | (y :: T), x, hx => by
      rcases List.mem_cons.1 hx with rfl | h
      · simp
      · have := list_le_sum g T x h
        simp only [List.map_cons, List.sum_cons]
        omega

lemma list_sum_le (g : α → ℕ) (M : ℕ) :
    ∀ (T : List α), (∀ x ∈ T, g x ≤ M) → (T.map g).sum ≤ T.length * M
  | [], _ => by simp
  | (y :: T), h => by
      have h1 := list_sum_le g M T (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h2 := h y (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      linarith

lemma list_length_le (g : α → ℕ) :
    ∀ (T : List α), (∀ x ∈ T, 1 ≤ g x) → T.length ≤ (T.map g).sum
  | [], _ => by simp
  | (y :: T), h => by
      have h1 := list_length_le g T (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h2 := h y (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

end lists

/-- Comparison of two filters with arbitrary decidability instances. -/
lemma lt_of_filter_iff {α : Type*} (s : Finset α) (q r : α → Prop) [iq : DecidablePred q]
    [ir : DecidablePred r] (h : ∀ x ∈ s, q x ↔ r x) (M : ℝ)
    (hr : ((s.filter r).card : ℝ) < M) : ((s.filter q).card : ℝ) < M := by
  rwa [Finset.filter_congr h]

/-! ## The graph of `f` -/

section graph

variable {p : ℕ} [Fact p.Prime]

/-- The graph of `f`. -/
def graph (f : ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.image (fun x => (x, f x))

lemma mem_graph {f : ZMod p → ZMod p} {P : ZMod p × ZMod p} : P ∈ graph f ↔ P.2 = f P.1 := by
  constructor
  · intro h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
    rfl
  · intro h
    exact Finset.mem_image.2 ⟨P.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

lemma graph_propP (e : ℕ) (f : ZMod p → ZMod p)
    (hf : ∀ c : ZMod p, (c = 0 ∨ c ^ e = 1) → Function.Bijective (fun x => f x - c * x)) :
    PropP p e (graph f) where
  card := by
    rw [graph, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h),
      Finset.card_univ, ZMod.card]
  x_inj := by
    intro P hP Q hQ h
    rw [mem_graph] at hP hQ
    exact Prod.ext h (by rw [hP, hQ, h])
  y_inj := by
    intro P hP Q hQ h
    rw [mem_graph] at hP hQ
    have h0 := (hf 0 (Or.inl rfl)).1
    have h1 : P.1 = Q.1 := h0 (by
      show f P.1 - 0 * P.1 = f Q.1 - 0 * Q.1
      rw [← hP, ← hQ, h, zero_mul, zero_mul])
    exact Prod.ext h1 h
  slope := by
    intro P hP Q hQ hne c hc h
    rw [mem_graph] at hP hQ
    have hc' := (hf c (Or.inr hc)).1
    have h1 : P.1 = Q.1 := hc' (by
      show f P.1 - c * P.1 = f Q.1 - c * Q.1
      rw [← hP, ← hQ]
      linear_combination -h)
    exact hne (Prod.ext h1 (by rw [hP, hQ, h1]))

lemma mem_swapSet {F : Type*} [Field F] {S : Finset (F × F)} {P : F × F} :
    P ∈ swapSet S ↔ (P.2, P.1) ∈ S := by
  rw [swapSet, Finset.mem_map_equiv]
  rfl

lemma swap_propP {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (h : PropP p e Γ) :
    PropP p e (swapSet Γ) where
  card := by rw [swapSet, Finset.card_map, h.card]
  x_inj := by
    intro P hP Q hQ hPQ
    rw [mem_swapSet] at hP hQ
    have h1 : (P.2, P.1) = (Q.2, Q.1) := h.y_inj _ hP _ hQ hPQ
    exact Prod.ext hPQ (congrArg Prod.fst h1)
  y_inj := by
    intro P hP Q hQ hPQ
    rw [mem_swapSet] at hP hQ
    have h1 : (P.2, P.1) = (Q.2, Q.1) := h.x_inj _ hP _ hQ hPQ
    exact Prod.ext (congrArg Prod.snd h1) hPQ
  slope := by
    intro P hP Q hQ hne c hc hs
    rw [mem_swapSet] at hP hQ
    have hne' : (P.2, P.1) ≠ (Q.2, Q.1) := fun h' =>
      hne (Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
    by_cases hc0 : c = 0
    · subst hc0
      have h2 : P.2 = Q.2 := by linear_combination -hs
      exact hne' (h.x_inj _ hP _ hQ h2)
    · have hci : c⁻¹ ^ e = 1 := by rw [inv_pow, hc, inv_one]
      refine h.slope _ hP _ hQ hne' c⁻¹ hci ?_
      show Q.1 - P.1 = c⁻¹ * (Q.2 - P.2)
      rw [hs, inv_mul_cancel_left₀ hc0]

lemma graph_not_line {f : ZMod p → ZMod p} (hna : ¬ ∃ a b : ZMod p, ∀ x, f x = a * x + b)
    (a b c : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ ∀ P ∈ graph f, a * P.1 + b * P.2 + c = 0 := by
  intro h
  have h' : ∀ x, a * x + b * f x + c = 0 := fun x => h (x, f x) (mem_graph.2 rfl)
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.2 hb)
    have h0 := h' 0
    have h1 := h' 1
    rw [hb] at h0 h1
    have : a = 0 := by linear_combination h1 - h0
    exact ha this
  · refine hna ⟨-a / b, -c / b, fun x => ?_⟩
    have h2 := h' x
    have hfx : f x = (-a * x - c) / b := by
      rw [eq_div_iff hb]
      linear_combination h2
    rw [hfx]
    ring

lemma line_swapSet (Γ : Finset (ZMod p × ZMod p)) (a b c : ZMod p) :
    (∀ P ∈ swapSet Γ, a * P.1 + b * P.2 + c = 0) ↔ ∀ P ∈ Γ, b * P.1 + a * P.2 + c = 0 := by
  constructor
  · intro h P hP
    have h1 : a * P.2 + b * P.1 + c = 0 := h (P.2, P.1) (mem_swapSet.2 hP)
    linear_combination h1
  · intro h P hP
    have h1 : b * P.2 + a * P.1 + c = 0 := h (P.2, P.1) (mem_swapSet.1 hP)
    linear_combination h1

lemma not_line {f : ZMod p → ZMod p} (hna : ¬ ∃ a b : ZMod p, ∀ x, f x = a * x + b)
    {Γ' : Finset (ZMod p × ZMod p)} (hΓ' : Γ' = graph f ∨ Γ' = swapSet (graph f))
    (a b c : ZMod p) (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ ∀ P ∈ Γ', a * P.1 + b * P.2 + c = 0 := by
  rcases hΓ' with rfl | rfl
  · exact graph_not_line hna a b c hab
  · rw [line_swapSet]
    exact graph_not_line hna b a c hab.symm

end graph

/-! ## Curves of bidegree (1,1) -/

section bideg

variable {F : Type*} [Field F]

lemma coeff_coeff_swap (Q : F[X][Y]) (i j : ℕ) :
    ((swap Q).coeff j).coeff i = (Q.coeff i).coeff j := by
  induction Q using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, coeff_add, hq, hr]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add q r hq hr => simp only [map_add, coeff_add, hq, hr]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h1 : n = i <;> by_cases h2 : m = j <;> simp [h1, h2, coeff_monomial]

lemma natDegree_coeff_le_degX (Q : F[X][Y]) (i : ℕ) : (Q.coeff i).natDegree ≤ degX Q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have hN' : (swap Q).natDegree < N := hN
  rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hN', coeff_zero]

lemma eval_form (a b c d x y : F) :
    (C (C a + C b * X) + C (C c + C d * X) * (Y : F[X][Y])).evalEval x y =
      a + b * x + (c + d * x) * y := by
  simp [evalEval]

lemma not_absIrred_of_form (a b c d : F) (hd : d ≠ 0) (hbc : b * c = a * d) :
    ¬ AbsIrred (C (C a + C b * X) + C (C c + C d * X) * (Y : F[X][Y])) := by
  intro hI
  have ha : a = d⁻¹ * b * c := by
    rw [mul_assoc, hbc, mul_comm a d, inv_mul_cancel_left₀ hd]
  have h1 : (C (C a) : F[X][Y]) = C (C d⁻¹) * C (C b) * C (C c) := by
    rw [ha]
    simp only [C_mul]
  have h2 : (C (C d⁻¹) : F[X][Y]) * C (C d) = 1 := by
    rw [← C_mul, ← C_mul, inv_mul_cancel₀ hd, C_1, C_1]
  have hfac : C (C a + C b * X) + C (C c + C d * X) * (Y : F[X][Y]) =
      C (C d⁻¹ * (C c + C d * X)) * (C (C b) + C (C d) * (Y : F[X][Y])) := by
    simp only [C_add, C_mul]
    linear_combination h1 - (C (C b) * C X + C (C c) * (Y : F[X][Y]) + C (C d) * C X * Y) * h2
  have hG : ∀ x y : F, (C (C d⁻¹ * (C c + C d * X)) : F[X][Y]).evalEval x y =
      d⁻¹ * (c + d * x) := fun x y => by simp [evalEval]
  have hH : ∀ x y : F, (C (C b) + C (C d) * (Y : F[X][Y])).evalEval x y = b + d * y :=
    fun x y => by simp [evalEval]
  have hdd : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  unfold AbsIrred at hI
  rw [hfac, Polynomial.map_mul] at hI
  set φ := algebraMap F (AlgebraicClosure F) with hφ
  rcases hI.isUnit_or_isUnit rfl with hu | hu
  · have hu' : IsUnit ((Polynomial.map (mapRingHom φ)
        (C (C d⁻¹ * (C c + C d * X)) : F[X][Y])).evalEval (φ (-c / d)) (φ 0)) :=
      hu.map (evalEvalRingHom (φ (-c / d)) (φ 0))
    rw [map_mapRingHom_evalEval, hG] at hu'
    have hz : d⁻¹ * (c + d * (-c / d)) = 0 := by
      linear_combination (-c * d⁻¹) * hdd
    rw [hz, map_zero] at hu'
    exact not_isUnit_zero hu'
  · have hu' : IsUnit ((Polynomial.map (mapRingHom φ)
        (C (C b) + C (C d) * (Y : F[X][Y]))).evalEval (φ 0) (φ (-b / d))) :=
      hu.map (evalEvalRingHom (φ 0) (φ (-b / d)))
    rw [map_mapRingHom_evalEval, hH] at hu'
    have hz : b + d * (-b / d) = 0 := by
      linear_combination (-b) * hdd
    rw [hz, map_zero] at hu'
    exact not_isUnit_zero hu'

lemma form_cases (a b c d : F) (Θ : F[X][Y])
    (hΘ : Θ = C (C a + C b * X) + C (C c + C d * X) * Y)
    (hI : AbsIrred Θ) (hcd : c ≠ 0 ∨ d ≠ 0) :
    (∃ a' b' c' : F, (a' ≠ 0 ∨ b' ≠ 0) ∧
      ∀ x y, Θ.evalEval x y = 0 ↔ a' * x + b' * y + c' = 0) ∨
    (∃ x₀ y₀ D : F, D ≠ 0 ∧ ∀ x y, Θ.evalEval x y = 0 ↔ (x - x₀) * (y - y₀) = D) := by
  have hev : ∀ x y, Θ.evalEval x y = a + b * x + (c + d * x) * y := fun x y => by
    rw [hΘ]
    exact eval_form a b c d x y
  by_cases hd : d = 0
  · left
    refine ⟨b, c, a, Or.inr (hcd.resolve_right (not_not.2 hd)), fun x y => ?_⟩
    rw [hev, hd]
    constructor <;> intro h <;> linear_combination h
  · right
    refine ⟨-c / d, -b / d, (b * c - a * d) / d ^ 2, ?_, fun x y => ?_⟩
    · intro hD
      have h0 := (div_eq_zero_iff.1 hD).resolve_right (pow_ne_zero 2 hd)
      have hbc : b * c = a * d := by linear_combination h0
      rw [hΘ] at hI
      exact not_absIrred_of_form a b c d hd hbc hI
    · rw [hev]
      have key : (x - -c / d) * (y - -b / d) - (b * c - a * d) / d ^ 2 =
          (a + b * x + (c + d * x) * y) / d := by
        linear_combination (-(x * y) + a * d⁻¹) * (mul_inv_cancel₀ hd)
      constructor
      · intro h
        rw [← sub_eq_zero, key, h, zero_div]
      · intro h
        rw [← sub_eq_zero, key, div_eq_zero_iff] at h
        exact h.resolve_right hd

/-- A absolutely irreducible curve of bidegree (1,1) is a line or a hyperbola. -/
lemma bideg11_cases (Θ : F[X][Y]) (hI : AbsIrred Θ) (h1 : degX Θ = 1) (h2 : Θ.natDegree = 1) :
    (∃ a' b' c' : F, (a' ≠ 0 ∨ b' ≠ 0) ∧
      ∀ x y, Θ.evalEval x y = 0 ↔ a' * x + b' * y + c' = 0) ∨
    (∃ x₀ y₀ D : F, D ≠ 0 ∧ ∀ x y, Θ.evalEval x y = 0 ↔ (x - x₀) * (y - y₀) = D) := by
  have e0 := eq_X_add_C_of_natDegree_le_one ((natDegree_coeff_le_degX Θ 0).trans h1.le)
  have e1 := eq_X_add_C_of_natDegree_le_one ((natDegree_coeff_le_degX Θ 1).trans h1.le)
  have eΘ := eq_X_add_C_of_natDegree_le_one h2.le
  have e0' : C ((Θ.coeff 0).coeff 0) + C ((Θ.coeff 0).coeff 1) * X = Θ.coeff 0 := by
    exact (add_comm _ _).trans e0.symm
  have e1' : C ((Θ.coeff 1).coeff 0) + C ((Θ.coeff 1).coeff 1) * X = Θ.coeff 1 := by
    exact (add_comm _ _).trans e1.symm
  have hform : Θ = C (C ((Θ.coeff 0).coeff 0) + C ((Θ.coeff 0).coeff 1) * X) +
      C (C ((Θ.coeff 1).coeff 0) + C ((Θ.coeff 1).coeff 1) * X) * Y := by
    rw [e0', e1']
    exact eΘ.trans (add_comm _ _)
  have hne : Θ.coeff 1 ≠ 0 := by
    have h3 : Θ.coeff Θ.natDegree ≠ 0 := by
      rw [coeff_natDegree, Ne, leadingCoeff_eq_zero]
      rintro rfl
      simp at h2
    rwa [h2] at h3
  refine form_cases _ _ _ _ Θ hform hI ?_
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  apply hne
  rw [← e1', hcon.1, hcon.2]
  simp

end bideg

end

end Fin
end IndexK
