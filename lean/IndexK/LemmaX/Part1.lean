/-
Lemma 13 (other curves), part 1: the exchange of the two variables.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

noncomputable section

namespace LX

theorem coeff_coeff_swap {R : Type*} [CommSemiring R] (Q : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap Q).coeff i).coeff j = (Q.coeff j).coeff i := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial, coeff_monomial, coeff_monomial]
      by_cases h1 : m = i <;> by_cases h2 : n = j <;> simp [h1, h2, coeff_monomial]

theorem evalEval_swap {R : Type*} [CommSemiring R] (Q : R[X][Y]) (x y : R) :
    (Bivariate.swap Q).evalEval x y = Q.evalEval y x := by
  have h := Bivariate.aevalAeval_swap (R := R) (A := R) x y Q
  simpa only [coe_aevalAeval_eq_evalEval] using h

theorem swap_map_mapRingHom {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (Q : R[X][Y]) :
    Bivariate.swap (Q.map (mapRingHom f)) = (Bivariate.swap Q).map (mapRingHom f) := by
  ext i j
  simp only [coeff_coeff_swap, coeff_map, coe_mapRingHom]

theorem eval_C_eq_map_swap {R : Type*} [CommSemiring R] (Q : R[X][Y]) (y : R) :
    Q.eval (C y) = (Bivariate.swap Q).map (evalRingHom y) := by
  ext i
  rw [coeff_map, coe_evalRingHom, eval_eq_sum_range, finsetSum_coeff,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_coeff_swap_le Q i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_coeff_swap, ← C_pow, coeff_mul_C]
where
  natDegree_coeff_swap_le (Q : R[X][Y]) (i : ℕ) :
      ((Bivariate.swap Q).coeff i).natDegree ≤ Q.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hN, coeff_zero]

theorem map_eval_comm {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (Q : R[X][Y]) (y : R) :
    (Q.map (evalRingHom y)).map f = (Q.map (mapRingHom f)).map (evalRingHom (f y)) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom, eval_map, eval₂_at_apply]

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F]

theorem degX_swap (Q : F[X][Y]) : degX (Bivariate.swap Q) = Q.natDegree := by
  unfold degX
  rw [Bivariate.swap_swap_apply]

theorem natDegree_coeff_le_degX (Q : F[X][Y]) (i : ℕ) : (Q.coeff i).natDegree ≤ degX Q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have h : (Bivariate.swap Q).coeff N = 0 := coeff_eq_zero_of_natDegree_lt hN
  rw [← coeff_coeff_swap, h, coeff_zero]

theorem degX_le_of_coeff {Q : F[X][Y]} {B : ℕ} (h : ∀ i, (Q.coeff i).natDegree ≤ B) :
    degX Q ≤ B := by
  unfold degX
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext i
  rw [coeff_coeff_swap, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i) hN)

theorem absIrred_swap {Ψ : F[X][Y]} (h : AbsIrred Ψ) : AbsIrred (Bivariate.swap Ψ) := by
  unfold AbsIrred at *
  rw [← swap_map_mapRingHom]
  exact (MulEquiv.irreducible_iff (Bivariate.swap (R := AlgebraicClosure F))).mpr h

theorem mem_swapSet {S : Finset (F × F)} {P : F × F} : P ∈ swapSet S ↔ (P.2, P.1) ∈ S := by
  unfold swapSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    exact h
  · intro h
    exact ⟨(P.2, P.1), h, rfl⟩

theorem card_swapSet (S : Finset (F × F)) : (swapSet S).card = S.card := Finset.card_map _

theorem zerosOn_swap (S : Finset (F × F)) (Q : F[X][Y]) :
    zerosOn (swapSet S) (Bivariate.swap Q) = swapSet (zerosOn S Q) := by
  ext P
  rw [mem_swapSet]
  unfold zerosOn
  rw [Finset.mem_filter, Finset.mem_filter, mem_swapSet, evalEval_swap]

theorem propP_swapSet {p e : ℕ} {Γ : Finset (ZMod p × ZMod p)} [Fact p.Prime]
    (h : PropP p e Γ) : PropP p e (swapSet Γ) where
  card := by rw [card_swapSet]; exact h.card
  x_inj := fun P hP Q hQ hPQ => by
    rw [mem_swapSet] at hP hQ
    have h1 := h.y_inj _ hP _ hQ hPQ
    exact Prod.ext hPQ (congrArg Prod.fst h1)
  y_inj := fun P hP Q hQ hPQ => by
    rw [mem_swapSet] at hP hQ
    have h1 := h.x_inj _ hP _ hQ hPQ
    exact Prod.ext (congrArg Prod.snd h1) hPQ
  slope := fun P hP Q hQ hne c hc heq => by
    rw [mem_swapSet] at hP hQ
    have hne' : (P.2, P.1) ≠ (Q.2, Q.1) := fun hh =>
      hne (Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh))
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul, sub_eq_zero] at heq
      exact hne' (h.x_inj _ hP _ hQ heq.symm)
    · refine h.slope _ hP _ hQ hne' c⁻¹ (by rw [inv_pow, hc, inv_one]) ?_
      show Q.1 - P.1 = c⁻¹ * (Q.2 - P.2)
      rw [heq, inv_mul_cancel_left₀ hc0]

end LX

end

end IndexK
