/-
Lemma 19 (`LemmaF`), the factorization of polynomials of degree one in `x` (`LemmaFac1`) and the
description of primitive polynomials of bidegree `(1,1)` (`LemmaBridge`).
-/
import IndexK.Index4.Defs
import IndexK.Inc.Part1
import IndexK.Final.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Tools

noncomputable section

variable {F : Type*} [Field F]

/-! ## Lemma 19 -/

/-- Restriction of functions along an inclusion of point sets. -/
def restr {S S' : Finset (F × F)} (h : S ⊆ S') : (S' → F) →ₗ[F] (S → F) :=
  LinearMap.funLeft F F (fun P : S => (⟨P.1, h P.2⟩ : S'))

theorem restr_comp {S S' : Finset (F × F)} (h : S ⊆ S') :
    (restr h) ∘ₗ (evalMap S') = evalMap S := by
  ext Q P
  rfl

/-- Multiplication by the function induced by `Φ`. -/
def mulFun (T : Finset (F × F)) (Φ : F[X][Y]) : (T → F) →ₗ[F] (T → F) where
  toFun g P := Φ.evalEval P.1.1 P.1.2 * g P
  map_add' g h := by funext P; simp [mul_add]
  map_smul' c g := by funext P; simp [mul_left_comm]

theorem mulFun_evalMap (T : Finset (F × F)) (Φ Q : F[X][Y]) :
    mulFun T Φ (evalMap T Q) = evalMap T (Φ * Q) := by
  funext P
  show Φ.evalEval P.1.1 P.1.2 * Q.evalEval P.1.1 P.1.2 = (Φ * Q).evalEval P.1.1 P.1.2
  rw [evalEval_mul]

theorem lemmaF_part1 (S T : Finset (F × F)) (V : Submodule F F[X][Y]) :
    Module.finrank F (V.map (evalMap S)) +
        Module.finrank F ((V ⊓ LinearMap.ker (evalMap S)).map (evalMap T)) ≤
      Module.finrank F (V.map (evalMap (S ∪ T))) := by
  have hS : S ⊆ S ∪ T := Finset.subset_union_left
  have hT : T ⊆ S ∪ T := Finset.subset_union_right
  have h1 := IncP.genRank (restr hS) (V.map (evalMap (S ∪ T)))
  rw [← Submodule.map_comp, restr_comp] at h1
  have h2 : (V ⊓ LinearMap.ker (evalMap S)).map (evalMap T) =
      ((V ⊓ LinearMap.ker (evalMap S)).map (evalMap (S ∪ T))).map (restr hT) := by
    rw [← Submodule.map_comp, restr_comp]
  have h3 : (V ⊓ LinearMap.ker (evalMap S)).map (evalMap (S ∪ T)) ≤
      V.map (evalMap (S ∪ T)) ⊓ LinearMap.ker (restr hS) := by
    rintro _ ⟨Q, ⟨hQV, hQS⟩, rfl⟩
    refine ⟨Submodule.mem_map_of_mem hQV, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hQS ⊢
    have : ((restr hS) ∘ₗ (evalMap (S ∪ T))) Q = 0 := by rw [restr_comp]; exact hQS
    exact this
  have h4 := Submodule.finrank_map_le (restr hT)
    ((V ⊓ LinearMap.ker (evalMap S)).map (evalMap (S ∪ T)))
  have h5 := Submodule.finrank_mono h3
  rw [h2]
  omega

theorem lemmaF_part2 (S T : Finset (F × F)) (V : Submodule F F[X][Y]) (Φ : F[X][Y])
    (hS : ∀ P ∈ S, Φ.evalEval P.1 P.2 = 0) (hT : ∀ P ∈ T, Φ.evalEval P.1 P.2 ≠ 0)
    (W : Submodule F F[X][Y]) (hW : ∀ Q ∈ W, Φ * Q ∈ V) :
    Module.finrank F (W.map (evalMap T)) ≤
      Module.finrank F ((V ⊓ LinearMap.ker (evalMap S)).map (evalMap T)) := by
  have hinj : Function.Injective (mulFun T Φ) := by
    intro g h hgh
    funext P
    have := congrFun hgh P
    exact mul_left_cancel₀ (hT P.1 P.2) this
  have h1 : (W.map (evalMap T)).map (mulFun T Φ) ≤
      (V ⊓ LinearMap.ker (evalMap S)).map (evalMap T) := by
    rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    rw [mulFun_evalMap]
    refine Submodule.mem_map_of_mem ⟨hW Q hQ, ?_⟩
    rw [SetLike.mem_coe, IncP.mem_ker_evalMap]
    intro P hP
    rw [evalEval_mul, hS P hP, zero_mul]
  have h2 := (Submodule.equivMapOfInjective (mulFun T Φ) hinj (W.map (evalMap T))).finrank_eq
  have h3 := Submodule.finrank_mono h1
  omega

theorem lemmaF (F : Type*) [Field F] : LemmaF F := by
  intro S T _ V
  exact ⟨lemmaF_part1 S T V, fun Φ hS hT W hW => lemmaF_part2 S T V Φ hS hT W hW⟩

/-! ## Factorization of polynomials of degree one in `x` -/

theorem phi_mul (G A B : F[X]) : phi (G * A) (G * B) = G.map C * phi A B := by
  unfold phi
  rw [Polynomial.map_mul, Polynomial.map_mul]
  ring

theorem eq_phi_swap {Q : F[X][Y]} (h : (swap Q).natDegree ≤ 1) :
    Q = phi ((swap Q).coeff 0) ((swap Q).coeff 1) := by
  have h1 := eq_X_add_C_of_natDegree_le_one h
  have h2 : swap (swap Q) = swap (C ((swap Q).coeff 1) * X + C ((swap Q).coeff 0)) :=
    congrArg swap h1
  rw [swap_swap_apply, map_add, map_mul, swap_C, swap_C, swap_Y] at h2
  unfold phi
  rw [add_comm, mul_comm]
  exact h2

theorem lemmaFac1 (F : Type*) [Field F] : LemmaFac1 F := by
  intro b Q hQ hdeg
  rw [IncP.mem_PolLT] at hQ
  obtain ⟨hy, hx⟩ := hQ
  have hsw : (swap Q).natDegree ≤ 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    ext i
    rw [Fin.coeff_coeff_swap, hx i N hN, coeff_zero]
  have hQphi := eq_phi_swap hsw
  set A1 := (swap Q).coeff 0 with hA1
  set B1 := (swap Q).coeff 1 with hB1
  have hB1ne : B1 ≠ 0 := by
    intro h0
    apply hdeg
    have h1 := eq_X_add_C_of_natDegree_le_one hsw
    rw [← hB1, h0, C_0, zero_mul, zero_add] at h1
    unfold degX
    rw [h1, natDegree_C]
  have hdA : A1.natDegree ≤ b := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hA1, Fin.coeff_coeff_swap, hy N hN, coeff_zero]
  have hdB : B1.natDegree ≤ b := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hB1, Fin.coeff_coeff_swap, hy N hN, coeff_zero]
  obtain ⟨A, hA⟩ := EuclideanDomain.gcd_dvd_left A1 B1
  obtain ⟨B, hB⟩ := EuclideanDomain.gcd_dvd_right A1 B1
  set G := EuclideanDomain.gcd A1 B1 with hG
  have hGne : G ≠ 0 := by
    intro h0
    apply hB1ne
    rw [hB, h0, zero_mul]
  have hBne : B ≠ 0 := by
    intro h0
    apply hB1ne
    rw [hB, h0, mul_zero]
  have hcop : IsCoprime A B := by
    have h1 := EuclideanDomain.gcd_eq_gcd_ab A1 B1
    rw [← hG] at h1
    refine ⟨EuclideanDomain.gcdA A1 B1, EuclideanDomain.gcdB A1 B1, ?_⟩
    apply mul_left_cancel₀ hGne
    calc G * (EuclideanDomain.gcdA A1 B1 * A + EuclideanDomain.gcdB A1 B1 * B)
        = G * A * EuclideanDomain.gcdA A1 B1 + G * B * EuclideanDomain.gcdB A1 B1 := by ring
      _ = G * 1 := by rw [← hA, ← hB, ← h1, mul_one]
  have hGB : G.natDegree + B.natDegree ≤ b := by
    rw [← natDegree_mul hGne hBne, ← hB]; exact hdB
  have hGA : G.natDegree + A.natDegree ≤ b := by
    by_cases hA0 : A = 0
    · rw [hA0, natDegree_zero]; omega
    · rw [← natDegree_mul hGne hA0, ← hA]; exact hdA
  refine ⟨G, A, B, max A.natDegree B.natDegree, hGne, ⟨hBne, hcop, rfl⟩, ?_, ?_⟩
  · rw [← phi_mul, ← hA, ← hB]; exact hQphi
  · rcases max_cases A.natDegree B.natDegree with h | h <;> omega

/-! ## Primitive polynomials of bidegree `(1,1)` -/

theorem bridge1 (A B : F[X]) (h : Prim A B 1) :
    (∃ a b c : F, a ≠ 0 ∧ b ≠ 0 ∧ ∀ x y, (phi A B).evalEval x y = a * x + b * y + c) ∨
    (∃ x₀ y₀ D m : F, D ≠ 0 ∧ m ≠ 0 ∧
      ∀ x y, (phi A B).evalEval x y = m * ((x - x₀) * (y - y₀) - D)) := by
  obtain ⟨hB, hcop, hmax⟩ := h
  have hdA : A.natDegree ≤ 1 := hmax ▸ le_max_left _ _
  have hdB : B.natDegree ≤ 1 := hmax ▸ le_max_right _ _
  have eA := eq_X_add_C_of_natDegree_le_one hdA
  have eB := eq_X_add_C_of_natDegree_le_one hdB
  set a1 := A.coeff 1
  set a0 := A.coeff 0
  set b1 := B.coeff 1
  set b0 := B.coeff 0
  have hev : ∀ x y, (phi A B).evalEval x y = a1 * y + a0 + x * (b1 * y + b0) := by
    intro x y
    rw [evalEval_phi, eA, eB]
    simp
  by_cases hb1 : b1 = 0
  · left
    have eB' : B = C b0 := by rw [eB, hb1, C_0, zero_mul, zero_add]
    have hb0 : b0 ≠ 0 := by
      intro h0
      apply hB
      rw [eB', h0, C_0]
    have ha1 : a1 ≠ 0 := by
      intro h0
      have eA' : A = C a0 := by rw [eA, h0, C_0, zero_mul, zero_add]
      rw [eA', eB', natDegree_C, natDegree_C] at hmax
      simp at hmax
    refine ⟨b0, a1, a0, hb0, ha1, ?_⟩
    intro x y
    rw [hev, hb1]
    ring
  · right
    have hD : a1 * b0 - a0 * b1 ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := hcop
      have h1 := congrArg (Polynomial.eval (-b0 / b1)) huv
      rw [eval_add, eval_mul, eval_mul, eval_one] at h1
      have hAe : A.eval (-b0 / b1) = 0 := by
        rw [eA]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        field_simp
        linear_combination -h0
      have hBe : B.eval (-b0 / b1) = 0 := by
        rw [eB]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        field_simp
        ring
      rw [hAe, hBe, mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    refine ⟨-a1 / b1, -b0 / b1, (a1 * b0 - a0 * b1) / b1 ^ 2, b1,
      div_ne_zero hD (pow_ne_zero 2 hb1), hb1, ?_⟩
    intro x y
    rw [hev]
    field_simp
    ring

theorem bridge2 (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ A B : F[X], Prim A B 1 ∧ ∀ x y, (phi A B).evalEval x y = a * x + b * y + c := by
  refine ⟨C b * X + C c, C a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h0
    exact ha (C_eq_zero.1 h0)
  · exact ⟨0, C a⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ ha, C_1]⟩
  · rw [natDegree_linear hb, natDegree_C]
    rfl
  · intro x y
    rw [evalEval_phi]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    ring

theorem lemmaBridge (F : Type*) [Field F] : LemmaBridge F :=
  ⟨fun A B h => bridge1 A B h, fun a b c ha hb => bridge2 a b c ha hb⟩

end

end Tools
end IndexK

#print axioms IndexK.Tools.lemmaF
#print axioms IndexK.Tools.lemmaFac1
#print axioms IndexK.Tools.lemmaBridge
