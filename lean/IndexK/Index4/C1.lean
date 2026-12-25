/-
Lemma 20 (`lem:C1`) of the paper: for `Φ = A(y) + x B(y)` primitive of bidegree `(1, v)`, `v ≥ 1`,
and a finite set `S` of points of `Φ = 0` with distinct `y`-coordinates,
(a) `h_S(a', b') = min(|S|, a' v + b' + 1)` for `b' ≥ v - 1`;
(b) a polynomial `Q ∈ Pol_{a',b'}` not divisible by `Φ` vanishes at `≤ a' v + b'` points of `S`.
-/
import IndexK.Index4.C1.Part1

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace C1

noncomputable section

variable {F : Type*} [Field F]

theorem B_ne_zero {A B : F[X]} (hc : IsCoprime A B) {x y : F}
    (h : (phi A B).evalEval x y = 0) : B.eval y ≠ 0 := by
  intro hB
  rw [evalEval_phi, hB, mul_zero, add_zero] at h
  obtain ⟨u, w, huw⟩ := hc
  have := congrArg (eval y) huw
  rw [eval_add, eval_mul, eval_mul, h, hB, mul_zero, mul_zero, add_zero, eval_one] at this
  exact zero_ne_one this

theorem eval_eps_swap {A B : F[X]} {a : ℕ} {Q : F[X][Y]} (hT : (swap Q).natDegree ≤ a)
    {x y : F} (h : (phi A B).evalEval x y = 0) :
    (eps A B a (swap Q)).eval y = B.eval y ^ a * Q.evalEval x y := by
  rw [evalEval_phi] at h
  rw [eval_eps A B a _ x y h, evalEval_eq_sum hT]

theorem partB {A B : F[X]} {v : ℕ} (hP : Prim A B v) {S : Finset (F × F)} (hy : YInj S)
    (hS : ∀ P ∈ S, (phi A B).evalEval P.1 P.2 = 0) {a b : ℕ} {Q : F[X][Y]}
    (hQ : Q ∈ PolLT F (a + 1) (b + 1)) (hnd : ¬ phi A B ∣ Q) :
    (zerosOn S Q).card ≤ a * v + b := by
  obtain ⟨_, hc, hmax⟩ := hP
  have hA : A.natDegree ≤ v := by rw [← hmax]; exact le_max_left _ _
  have hB : B.natDegree ≤ v := by rw [← hmax]; exact le_max_right _ _
  obtain ⟨h1, h2⟩ := swap_of_mem hQ
  have hg0 : eps A B a (swap Q) ≠ 0 := fun h0 => hnd (phi_dvd_of_eps hc h1 h0)
  have hdeg : (eps A B a (swap Q)).natDegree ≤ a * v + b := natDegree_eps_le hA hB h2
  refine le_trans ?_ hdeg
  refine le_trans ?_ (card_roots' _)
  refine le_trans ?_ (Multiset.toFinset_card_le _)
  refine Finset.card_le_card_of_injOn (fun P => P.2) ?_ ?_
  · intro P hP
    simp only [Finset.mem_coe, zerosOn, Finset.mem_filter] at hP
    have : P.2 ∈ (eps A B a (swap Q)).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def, eval_eps_swap h1 (hS P hP.1), hP.2,
        mul_zero]
    exact Finset.mem_coe.2 this
  · intro P hP P' hP' h
    simp only [Finset.mem_coe, zerosOn, Finset.mem_filter] at hP hP'
    exact hy P hP.1 P' hP'.1 h

/-- Multiplication of functions on `S` by `B(y)^a`. -/
def D (S : Finset (F × F)) (B : F[X]) (a : ℕ) : (S → F) →ₗ[F] (S → F) where
  toFun f P := B.eval P.1.2 ^ a * f P
  map_add' f g := by funext P; simp [mul_add]
  map_smul' c f := by funext P; simp [mul_left_comm]

theorem partA {A B : F[X]} {v : ℕ} (hP : Prim A B v) (hv : 1 ≤ v) {S : Finset (F × F)}
    (hy : YInj S) (hS : ∀ P ∈ S, (phi A B).evalEval P.1 P.2 = 0) (a b : ℕ) (hb : v ≤ b + 1) :
    hLT S (a + 1) (b + 1) = min S.card (a * v + b + 1) := by
  obtain ⟨_, hc, hmax⟩ := hP
  have hA : A.natDegree ≤ v := by rw [← hmax]; exact le_max_left _ _
  have hB : B.natDegree ≤ v := by rw [← hmax]; exact le_max_right _ _
  have hD : Function.Injective (D S B a) := by
    intro f g hfg
    funext P
    have h : B.eval P.1.2 ^ a * f P = B.eval P.1.2 ^ a * g P := congrFun hfg P
    exact mul_left_cancel₀ (pow_ne_zero a (B_ne_zero hc (hS P.1 P.2))) h
  have key : ((PolLT F (a + 1) (b + 1)).map (evalMap S)).map (D S B a) =
      (PolLT F 1 (a * v + b + 1)).map (evalMap S) := by
    ext f
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := swap_of_mem hQ
      refine ⟨swap (C (eps A B a (swap Q))), mem_of_swap (a := 0) (b := a * v + b) ?_ ?_, ?_⟩
      · rw [swap_swap_apply]; exact (natDegree_C _).le
      · intro i
        rw [swap_swap_apply, coeff_C]
        split_ifs
        · exact natDegree_eps_le hA hB h2
        · simp
      · funext P
        show (swap (C (eps A B a (swap Q)))).evalEval P.1.1 P.1.2 =
          B.eval P.1.2 ^ a * Q.evalEval P.1.1 P.1.2
        rw [evalEval_swap_C, eval_eps_swap h1 (hS P.1 P.2)]
    · rintro ⟨G, hG, rfl⟩
      obtain ⟨h1, h2⟩ := swap_of_mem (a := 0) (b := a * v + b) hG
      obtain ⟨T, t1, t2, e⟩ := eps_surj hc hmax hv hb a ((swap G).coeff 0) (h2 0)
      have t1' : (swap (swap T)).natDegree ≤ a := by rw [swap_swap_apply]; exact t1
      refine ⟨evalMap S (swap T), ⟨swap T, mem_of_swap t1'
        (by rw [swap_swap_apply]; exact t2), rfl⟩, ?_⟩
      funext P
      show B.eval P.1.2 ^ a * (swap T).evalEval P.1.1 P.1.2 = G.evalEval P.1.1 P.1.2
      rw [← eval_eps_swap t1' (hS P.1 P.2), swap_swap_apply, e, evalEval_eq_sum h1]
      simp
  have h3 : hLT S (a + 1) (b + 1) = hLT S 1 (a * v + b + 1) := by
    unfold hLT
    rw [← key]
    exact (Submodule.equivMapOfInjective (D S B a) hD _).finrank_eq
  rw [h3, IncP.partD hy]

end

/-- **Lemma 20** of the paper. -/
theorem lemmaC1 (F : Type*) [Field F] : LemmaC1 F := by
  intro A B v hP hv S hy hS a' b' hb
  exact ⟨partA hP hv hy hS a' b' hb, fun Q hQ hnd => partB hP hy hS hQ hnd⟩

end C1
end IndexK

#print axioms IndexK.C1.lemmaC1
