/-
Proposition 27 (index two, `propK2`) and the case `p = 5` of Theorem 2 (`thm2P5`).

Both proofs use: every `f : F_p → F_p` is a polynomial function of degree `≤ p - 1`, and for
`g ∈ F_p[x]` of degree `≤ p - 1`, `∑_x g(x) = -(coefficient of x^(p-1) in g)`.
-/
import IndexK.Index4.Defs
import IndexK.Square
import IndexK.Final.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace K2

section

variable {p : ℕ} [Fact p.Prime]

/-- `∑_x x^(p-1) = -1`. -/
theorem sum_pow_top : ∑ x : ZMod p, x ^ (p - 1) = -1 := by
  have hp := (Fact.out : p.Prime)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    zero_pow (by have := hp.two_le; omega), zero_add,
    Finset.sum_congr rfl
      (fun x hx => ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hx)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

/-- For `g` of degree `≤ p - 1`, `∑_x g(x)` is minus the coefficient of `x^(p-1)`. -/
theorem sum_eval (g : (ZMod p)[X]) (hg : g.natDegree ≤ p - 1) :
    ∑ x : ZMod p, g.eval x = - g.coeff (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have hlt : g.natDegree < p := by have := hp.two_le; omega
  simp_rw [Polynomial.eval_eq_sum_range' hlt]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [sum_pow_top, mul_neg, mul_one]
  · intro i hi hne
    rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) i
      (by rw [ZMod.card]; have := Finset.mem_range.1 hi; omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by have := hp.two_le; omega)) h

/-- `M_{t,i}` of the graph of `f` is `∑_x x^t f(x)^i`. -/
theorem sum_graph (f : ZMod p → ZMod p) (t i : ℕ) :
    ∑ P ∈ Fin.graph f, P.1 ^ t * P.2 ^ i = ∑ x : ZMod p, x ^ t * f x ^ i := by
  rw [Fin.graph, Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]

/-- Every function `F_p → F_p` is a polynomial function of degree `≤ p - 1`. -/
theorem exists_poly (f : ZMod p → ZMod p) :
    ∃ F : (ZMod p)[X], F.natDegree ≤ p - 1 ∧ ∀ x, F.eval x = f x := by
  have hinj : Set.InjOn (id : ZMod p → ZMod p) (Finset.univ : Finset (ZMod p)) :=
    Function.injective_id.injOn
  refine ⟨Lagrange.interpolate Finset.univ id f, ?_, fun x => ?_⟩
  · have h := Lagrange.degree_interpolate_lt f hinj
    rw [Finset.card_univ, ZMod.card] at h
    by_cases h0 : Lagrange.interpolate Finset.univ id f = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := (natDegree_lt_iff_degree_lt h0).2 h
      omega
  · exact Lagrange.eval_interpolate_at_node f hinj (Finset.mem_univ x)

/-- If `x^t F(x)^i` has degree exactly `p - 1`, then `∑_x x^t F(x)^i ≠ 0`. -/
theorem sum_ne_zero (F : (ZMod p)[X]) (hF0 : F ≠ 0) (t i : ℕ)
    (h : t + i * F.natDegree = p - 1) : ∑ x : ZMod p, x ^ t * F.eval x ^ i ≠ 0 := by
  have hG0 : (X ^ t * F ^ i : (ZMod p)[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hF0)
  have hdeg : (X ^ t * F ^ i : (ZMod p)[X]).natDegree = p - 1 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hF0), natDegree_X_pow,
      natDegree_pow, h]
  have hs := sum_eval (X ^ t * F ^ i) hdeg.le
  simp only [eval_mul, eval_pow, eval_X] at hs
  intro h0
  apply leadingCoeff_ne_zero.2 hG0
  rw [leadingCoeff, hdeg]
  rw [hs] at h0
  exact neg_eq_zero.1 h0

end

/-- **Proposition 27** of the paper (index two). -/
theorem propK2 (p : ℕ) [Fact p.Prime] (hSq : ∀ e, LemmaSquare2 p 2 e) : IndexStmt p 2 := by
  intro hdvd f hf
  have hp := (Fact.out : p.Prime)
  obtain ⟨e, he⟩ := hdvd
  have he' : (p - 1) / 2 = e := by omega
  rw [he'] at hf
  have hp2 := hp.two_le
  have hpe : p = 2 * e + 1 := by omega
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; omega
    · exact h
  have hM := hSq e le_rfl hpe (Fin.graph f) (Fin.graph_propP e f hf)
  obtain ⟨F, hFd, hFe⟩ := exists_poly f
  have hsum : ∀ t i, t ≤ e → i ≤ e → t + i ≤ p - 2 →
      ∑ x : ZMod p, x ^ t * F.eval x ^ i = 0 := by
    intro t i ht hi hti
    have h := hM t ht i hi hti
    rw [sum_graph] at h
    simpa only [hFe] using h
  have hd1 : F.natDegree ≤ 1 := by
    by_contra hcon
    have hd2 : 2 ≤ F.natDegree := by omega
    have hF0 : F ≠ 0 := by
      rintro rfl
      simp at hd2
    have hdp : F.natDegree ≤ 2 * e - 1 := by
      by_contra h
      have hd : 0 + 1 * F.natDegree = p - 1 := by omega
      exact sum_ne_zero F hF0 0 1 hd (hsum 0 1 (Nat.zero_le _) he1 (by omega))
    obtain ⟨i, hi1, hie, hlo, hhi⟩ :
        ∃ i, 1 ≤ i ∧ i ≤ e ∧ e ≤ i * F.natDegree ∧ i * F.natDegree ≤ 2 * e - 1 := by
      generalize F.natDegree = d at hd2 hdp
      by_cases hde : e < d
      · exact ⟨1, le_rfl, he1, by omega, by omega⟩
      · have h1 := Nat.div_add_mod (e + d - 1) d
        have h2 := Nat.mod_lt (e + d - 1) (show 0 < d by omega)
        have h5 : 1 ≤ (e + d - 1) / d := Nat.div_pos (by omega) (by omega)
        generalize (e + d - 1) / d = i at h1 h5
        have h3 : i * d = d * i := Nat.mul_comm _ _
        have h4 : i * 2 ≤ i * d := Nat.mul_le_mul_left i hd2
        exact ⟨i, h5, by omega, by omega, by omega⟩
    have h4 : i * 2 ≤ i * F.natDegree := Nat.mul_le_mul_left i hd2
    exact sum_ne_zero F hF0 (2 * e - i * F.natDegree) i (by omega)
      (hsum _ i (by omega) hie (by omega))
  have hF := eq_X_add_C_of_natDegree_le_one hd1
  refine ⟨F.coeff 1, F.coeff 0, fun x => ?_⟩
  have h := congrArg (eval x) hF
  rw [eval_add, eval_mul, eval_C, eval_C, eval_X] at h
  rw [← hFe x]
  exact h

/-- **Theorem 2 for `p = 5`** (§7.7 of the paper). -/
theorem thm2P5 : Thm2P5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro f hf
  have hP := Fin.graph_propP 1 f hf
  have hM := Sq.lemmaSquare 5 4 1 (by norm_num) (by norm_num) (Fin.graph f) hP
  obtain ⟨F, hFd, hFe⟩ := exists_poly f
  have hsum : ∀ t i, t ≤ 1 → i ≤ 1 → ∑ x : ZMod 5, x ^ t * F.eval x ^ i = 0 := by
    intro t i ht hi
    have h := hM t ht i hi
    rw [sum_graph] at h
    simpa only [hFe] using h
  have h02 : ∑ x : ZMod 5, x ^ 0 * F.eval x ^ 2 = 0 := by
    have h := Sq.sum_pow_of_injOn (Fin.graph f) hP.card Prod.snd
      (fun P hP' Q hQ h => hP.y_inj P hP' Q hQ h) 2 (by norm_num)
    have h2 := sum_graph f 0 2
    simp only [hFe]
    rw [← h2]
    simp only [pow_zero, one_mul]
    exact h
  have hd1 : F.natDegree ≤ 1 := by
    by_contra hcon
    have hF0 : F ≠ 0 := by
      rintro rfl
      simp at hcon
    have hFd' : F.natDegree ≤ 4 := hFd
    have h4 : F.natDegree ≠ 4 := fun h =>
      sum_ne_zero F hF0 0 1 (by omega) (hsum 0 1 (by omega) le_rfl)
    have h3 : F.natDegree ≠ 3 := fun h =>
      sum_ne_zero F hF0 1 1 (by omega) (hsum 1 1 le_rfl le_rfl)
    have h2 : F.natDegree ≠ 2 := fun h => sum_ne_zero F hF0 0 2 (by omega) h02
    omega
  have hF := eq_X_add_C_of_natDegree_le_one hd1
  refine ⟨F.coeff 1, F.coeff 0, fun x => ?_⟩
  have h := congrArg (eval x) hF
  rw [eval_add, eval_mul, eval_C, eval_C, eval_X] at h
  rw [← hFe x]
  exact h

#print axioms propK2
#print axioms thm2P5

end K2
end IndexK
