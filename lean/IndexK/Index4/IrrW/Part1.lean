/-
Proposition 23, case II-a, `w = 2`: algebraic part (valid over any field).
-/
import IndexK.Index4.Defs
import IndexK.Final.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace IrrW

noncomputable section

variable {F : Type*} [Field F]

/-- The discriminant `Δ = b₁² - 4 b₀ b₂` of `Ψ = b₂ y² + b₁ y + b₀`. -/
def disc (Ψ : F[X][Y]) : F[X] := Ψ.coeff 1 ^ 2 - 4 * Ψ.coeff 0 * Ψ.coeff 2

theorem quad_form {Ψ : F[X][Y]} (hdeg : Ψ.natDegree = 2) :
    Ψ = C (Ψ.coeff 2) * X ^ 2 + C (Ψ.coeff 1) * X + C (Ψ.coeff 0) :=
  eq_quadratic_of_degree_le_two (by exact_mod_cast degree_le_of_natDegree_le hdeg.le)

theorem evalEval_quad (b2 b1 b0 : F[X]) (x y : F) :
    (C b2 * X ^ 2 + C b1 * X + C b0 : F[X][Y]).evalEval x y =
      b2.eval x * y ^ 2 + b1.eval x * y + b0.eval x := by
  simp [evalEval]

/-- (i): at a point of the curve the discriminant is a square. -/
theorem disc_eval_isSquare {Ψ : F[X][Y]} (hdeg : Ψ.natDegree = 2) (x y : F)
    (h : Ψ.evalEval x y = 0) : IsSquare ((disc Ψ).eval x) := by
  have he := evalEval_quad (Ψ.coeff 2) (Ψ.coeff 1) (Ψ.coeff 0) x y
  rw [← quad_form hdeg, h] at he
  refine ⟨2 * (Ψ.coeff 2).eval x * y + (Ψ.coeff 1).eval x, ?_⟩
  simp only [disc, eval_sub, eval_mul, eval_pow, eval_ofNat]
  linear_combination (4 * (Ψ.coeff 2).eval x) * he

theorem natDegree_disc_le {Ψ : F[X][Y]} (hX : degX Ψ = 2) : (disc Ψ).natDegree ≤ 4 := by
  have h0 := Fin.natDegree_coeff_le_degX Ψ 0
  have h1 := Fin.natDegree_coeff_le_degX Ψ 1
  have h2 := Fin.natDegree_coeff_le_degX Ψ 2
  rw [hX] at h0 h1 h2
  have h4 : (4 : F[X]) = C 4 := (C_ofNat 4).symm
  unfold disc
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_pow_le).trans (by omega)
  · rw [h4, mul_assoc]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    omega

theorem key_identity (b2 b1 b0 G1 : F[X]) (h : b1 ^ 2 - 4 * b0 * b2 = G1 ^ 2) :
    (C (4 * b2) : F[X][Y]) * (C b2 * X ^ 2 + C b1 * X + C b0) =
      (C (2 * b2) * X + C (b1 - G1)) * (C (2 * b2) * X + C (b1 + G1)) := by
  have h' := congrArg (C : F[X] → F[X][Y]) h
  simp only [C_mul, C_sub, C_add, C_pow, C_ofNat] at h' ⊢
  linear_combination (-1 : F[X][Y]) * h'

theorem linear_ne_zero (a c : F[X]) (ha : a ≠ 0) : (C a * X + C c : F[X][Y]) ≠ 0 := by
  intro h
  have := congrArg (fun q : F[X][Y] => q.coeff 1) h
  simp at this
  exact ha this

/-- (ii): the discriminant of an irreducible `Ψ` of degree 2 in `y` is not a square. -/
theorem disc_ne_sq (h2 : (2 : F) ≠ 0) {Ψ : F[X][Y]} (hirr : Irreducible Ψ)
    (hdeg : Ψ.natDegree = 2) (G1 : F[X]) (h : disc Ψ = G1 ^ 2) : False := by
  have hb2 : Ψ.coeff 2 ≠ 0 := by
    have : Ψ.coeff 2 = Ψ.leadingCoeff := by rw [leadingCoeff, hdeg]
    rw [this]
    exact leadingCoeff_ne_zero.mpr hirr.ne_zero
  have h2' : (2 : F[X]) ≠ 0 := by
    rw [← C_ofNat 2]
    exact C_ne_zero.mpr h2
  have ha : 2 * Ψ.coeff 2 ≠ 0 := mul_ne_zero h2' hb2
  have key := key_identity (Ψ.coeff 2) (Ψ.coeff 1) (Ψ.coeff 0) G1 h
  rw [← quad_form hdeg] at key
  have hprime : Prime Ψ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdvd : Ψ ∣ (C (2 * Ψ.coeff 2) * X + C (Ψ.coeff 1 - G1)) *
      (C (2 * Ψ.coeff 2) * X + C (Ψ.coeff 1 + G1)) := by
    rw [← key]
    exact dvd_mul_left _ _
  rcases hprime.dvd_or_dvd hdvd with h1 | h1
  · have := Polynomial.natDegree_le_of_dvd h1 (linear_ne_zero _ _ ha)
    have := (natDegree_linear_le (a := 2 * Ψ.coeff 2) (b := Ψ.coeff 1 - G1))
    omega
  · have := Polynomial.natDegree_le_of_dvd h1 (linear_ne_zero _ _ ha)
    have := (natDegree_linear_le (a := 2 * Ψ.coeff 2) (b := Ψ.coeff 1 + G1))
    omega

theorem isUnit_of_natDegree_eq_zero {D : F[X]} (hD : D ≠ 0) (h : D.natDegree = 0) : IsUnit D := by
  rw [eq_C_of_natDegree_eq_zero h]
  refine isUnit_C.mpr (IsUnit.mk0 _ ?_)
  intro hc
  apply hD
  rw [eq_C_of_natDegree_eq_zero h, hc, C_0]

/-- Every nonzero polynomial is a square times a squarefree polynomial. -/
theorem exists_sq_mul_squarefree : ∀ (n : ℕ) (D : F[X]), D ≠ 0 → D.natDegree ≤ n →
    ∃ G S : F[X], D = G ^ 2 * S ∧ Squarefree S := by
  intro n
  induction n with
  | zero =>
    intro D hD hn
    exact ⟨1, D, by simp, (isUnit_of_natDegree_eq_zero hD (by omega)).squarefree⟩
  | succ n ih =>
    intro D hD hn
    by_cases hsq : Squarefree D
    · exact ⟨1, D, by simp, hsq⟩
    · unfold Squarefree at hsq
      push Not at hsq
      obtain ⟨x, ⟨D', hD'⟩, hx⟩ := hsq
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hD'
        exact hD hD'
      have hD'0 : D' ≠ 0 := by
        rintro rfl
        simp at hD'
        exact hD hD'
      have hxdeg : 1 ≤ x.natDegree := by
        by_contra hlt
        exact hx (isUnit_of_natDegree_eq_zero hx0 (by omega))
      have hdeg : D.natDegree = x.natDegree + x.natDegree + D'.natDegree := by
        rw [hD', natDegree_mul (mul_ne_zero hx0 hx0) hD'0, natDegree_mul hx0 hx0]
      obtain ⟨G, S, hGS, hS⟩ := ih D' hD'0 (by omega)
      exact ⟨x * G, S, by rw [hD', hGS]; ring, hS⟩

end

end IrrW

end IndexK
