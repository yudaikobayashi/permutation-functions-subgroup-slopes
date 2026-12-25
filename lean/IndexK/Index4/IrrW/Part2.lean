/-
Proposition 23, case II-a, `w = 2`: counting lemmas over `F_p`.
-/
import IndexK.Index4.IrrW.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace IrrW

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The points of `Γ` on the curve inject, by their `x`-coordinate, into the set of `x₀` at which
the discriminant is a square. -/
theorem card_zeros_le {Γ : Finset (ZMod p × ZMod p)} (hx : XInj Γ) {Ψ : (ZMod p)[X][Y]}
    (hdeg : Ψ.natDegree = 2) :
    (zerosOn Γ Ψ).card ≤
      (Finset.univ.filter (fun t : ZMod p => IsSquare ((disc Ψ).eval t))).card := by
  have hz : ∀ P : ZMod p × ZMod p, P ∈ (zerosOn Γ Ψ : Set (ZMod p × ZMod p)) →
      P ∈ Γ ∧ Ψ.evalEval P.1 P.2 = 0 := by
    intro P hP
    have hP' := Finset.mem_coe.mp hP
    simpa only [zerosOn, Finset.mem_filter] using hP'
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, disc_eval_isSquare hdeg P.1 P.2 (hz P hP).2⟩
  · intro P hP Q hQ h
    exact hx P (hz P hP).1 Q (hz Q hQ).1 h

/-- (iii): `Δ = c G₀²` with `c` a non-square. -/
theorem nonsq_case (c : ZMod p) (hc : ¬ IsSquare c) (G D : (ZMod p)[X]) (hD0 : D ≠ 0)
    (hD : D = G ^ 2 * C c) (hdeg : D.natDegree ≤ 4) :
    (Finset.univ.filter (fun t : ZMod p => IsSquare (D.eval t))).card ≤ 2 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, by simp⟩
  have hG0 : G ≠ 0 := by
    rintro rfl
    apply hD0
    rw [hD]
    simp
  have hGdeg : D.natDegree = 2 * G.natDegree := by
    rw [hD, natDegree_mul (pow_ne_zero 2 hG0) (C_ne_zero.mpr hc0), natDegree_pow, natDegree_C,
      add_zero]
  have hsub : Finset.univ.filter (fun t : ZMod p => IsSquare (D.eval t)) ⊆ G.roots.toFinset := by
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    rw [Multiset.mem_toFinset, mem_roots hG0, IsRoot.def]
    by_contra hg
    obtain ⟨r, hr⟩ := ht'
    rw [hD, eval_mul, eval_pow, eval_C] at hr
    apply hc
    refine ⟨r / G.eval t, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hg hg)]
    linear_combination hr
  calc _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
    _ ≤ G.natDegree := card_roots' G
    _ ≤ 2 := by omega

end

end IrrW

end IndexK
