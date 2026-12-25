/-
Facts on `PolLT`, `ILT`, `hLT`: membership, dimension, rank-nullity, products.
-/
import IndexK.Struct.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace St

noncomputable section

variable {F : Type*} [Field F]

lemma coeff_coeff_swap (Q : F[X][Y]) (i j : ℕ) :
    ((swap Q).coeff i).coeff j = (Q.coeff j).coeff i := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [swap_monomial_monomial]
      by_cases h1 : m = i <;> by_cases h2 : n = j <;> simp [coeff_monomial, h1, h2]

lemma mem_PolLT_coeff {A B : ℕ} {Q : F[X][Y]} :
    Q ∈ PolLT F A B ↔ Q.degree < B ∧ ∀ j : ℕ, (Q.coeff j).degree < A := by
  simp [PolLT, Submodule.mem_iInf, mem_degreeLT]

lemma mem_PolLT {A B : ℕ} {Q : F[X][Y]} :
    Q ∈ PolLT F A B ↔ Q.degree < B ∧ (swap Q).degree < A := by
  have h2 : (∀ j : ℕ, (Q.coeff j).degree < A) ↔ (swap Q).degree < A := by
    simp only [degree_lt_iff_coeff_zero]
    constructor
    · intro h m hm
      ext j
      rw [coeff_coeff_swap, h j m hm, coeff_zero]
    · intro h j m hm
      rw [← coeff_coeff_swap, h m hm, coeff_zero]
  rw [mem_PolLT_coeff, h2]

lemma swap_ne_zero {Q : F[X][Y]} (h : Q ≠ 0) : swap Q ≠ 0 := fun h0 =>
  h (by have := congrArg swap h0; rwa [swap_swap_apply, map_zero] at this)

lemma mem_PolLT' {A B : ℕ} {Q : F[X][Y]} (h : Q ≠ 0) :
    Q ∈ PolLT F A B ↔ Q.natDegree < B ∧ degX Q < A := by
  rw [mem_PolLT, degX, natDegree_lt_iff_degree_lt h, natDegree_lt_iff_degree_lt (swap_ne_zero h)]

lemma degX_mul {P Q : F[X][Y]} (hP : P ≠ 0) (hQ : Q ≠ 0) : degX (P * Q) = degX P + degX Q := by
  unfold degX
  rw [map_mul, natDegree_mul (swap_ne_zero hP) (swap_ne_zero hQ)]

lemma mem_ILT {S : Finset (F × F)} {A B : ℕ} {Q : F[X][Y]} :
    Q ∈ ILT S A B ↔ Q ∈ PolLT F A B ∧ ∀ P ∈ S, Q.evalEval P.1 P.2 = 0 := by
  unfold ILT
  rw [Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr Iff.rfl ⟨fun h P hP => congrFun h ⟨P, hP⟩, fun h => ?_⟩
  funext P
  exact h P.1 P.2

/-! ### Dimension of `PolLT` -/

/-- Parametrisation of `PolLT F A B` by coefficient vectors. -/
def polG (F : Type*) [Field F] (A B : ℕ) : (Fin B → degreeLT F A) →ₗ[F] F[X][Y] :=
  ∑ j : Fin B, ((monomial (j : ℕ) : F[X] →ₗ[F[X]] F[X][Y]).restrictScalars F) ∘ₗ
    (degreeLT F A).subtype ∘ₗ (LinearMap.proj j)

lemma polG_coeff (A B : ℕ) (c : Fin B → degreeLT F A) (m : ℕ) :
    (polG F A B c).coeff m = if h : m < B then (c ⟨m, h⟩ : F[X]) else 0 := by
  have h00 : polG F A B c = ∑ j : Fin B, monomial (j : ℕ) (c j : F[X]) := by
    simp [polG]
  have h0 : (polG F A B c).coeff m = ∑ j : Fin B, if (j : ℕ) = m then (c j : F[X]) else 0 := by
    rw [h00, finsetSum_coeff]
    exact Finset.sum_congr rfl fun j _ => coeff_monomial_apply.trans (if_congr eq_comm rfl rfl)
  rw [h0]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨m, h⟩ : Fin B)]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro e
      exact hj (Fin.ext e)
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro e
    exact h (e ▸ j.isLt)

lemma polG_injective (A B : ℕ) : Function.Injective (polG F A B) := by
  intro c c' h
  funext j
  have h1 := congrArg (fun Q : F[X][Y] => Q.coeff (j : ℕ)) h
  simp only [polG_coeff, j.isLt, dif_pos, Fin.eta] at h1
  exact Subtype.ext h1

lemma PolLT_eq_range (A B : ℕ) : PolLT F A B = LinearMap.range (polG F A B) := by
  ext Q
  rw [mem_PolLT_coeff, LinearMap.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ⟨Q.coeff j, mem_degreeLT.mpr (h2 j)⟩, ?_⟩
    apply Polynomial.ext
    intro m
    rw [polG_coeff]
    split_ifs with h
    · rfl
    · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h1 (by exact_mod_cast not_lt.mp h))).symm
  · rintro ⟨c, rfl⟩
    constructor
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [polG_coeff, dif_neg (by omega)]
    · intro j
      rw [polG_coeff]
      split_ifs with h
      · exact mem_degreeLT.mp (c ⟨j, h⟩).2
      · rw [degree_zero]
        exact WithBot.bot_lt_coe _

instance PolLT_finite (A B : ℕ) : FiniteDimensional F (PolLT F A B) := by
  rw [PolLT_eq_range]
  infer_instance

lemma finrank_PolLT (A B : ℕ) : Module.finrank F (PolLT F A B) = A * B := by
  rw [PolLT_eq_range, LinearMap.finrank_range_of_inj (polG_injective A B),
    Module.finrank_pi_fintype]
  simp [finrank_degreeLT, mul_comm]

/-- Rank-nullity for the restriction map. -/
lemma hLT_add_finrank_ILT (S : Finset (F × F)) (A B : ℕ) :
    hLT S A B + Module.finrank F (ILT S A B) = A * B := by
  have h := LinearMap.finrank_range_add_finrank_ker (K := F) (V := PolLT F A B)
    (V₂ := S → F) ((evalMap S).domRestrict (PolLT F A B))
  rw [finrank_PolLT] at h
  have h1 : LinearMap.range ((evalMap S).domRestrict (PolLT F A B)) =
      (PolLT F A B).map (evalMap S) := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  have h2 : Module.finrank F (LinearMap.ker ((evalMap S).domRestrict (PolLT F A B))) =
      Module.finrank F (ILT S A B) := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp]
    rw [(Submodule.equivMapOfInjective (PolLT F A B).subtype (Submodule.injective_subtype _)
      (Submodule.comap (PolLT F A B).subtype (LinearMap.ker (evalMap S)))).finrank_eq,
      Submodule.map_comap_subtype]
    rfl
  rw [h1, h2] at h
  exact h

/-! ### Monotonicity and multiplication by `y` -/

lemma ILT_succ {S : Finset (F × F)} {A B : ℕ} {Q : F[X][Y]} (h : Q ∈ ILT S A B) :
    Q ∈ ILT S A (B + 1) := by
  rw [mem_ILT, mem_PolLT] at h ⊢
  refine ⟨⟨lt_of_lt_of_le h.1.1 (by exact_mod_cast Nat.le_succ B), h.1.2⟩, h.2⟩

lemma ILT_Y_mul {S : Finset (F × F)} {A B : ℕ} {Q : F[X][Y]} (h : Q ∈ ILT S A B) :
    (X : F[X][Y]) * Q ∈ ILT S A (B + 1) := by
  rw [mem_ILT, mem_PolLT] at h ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_X_mul]
    exact (degree_lt_iff_coeff_zero _ _).mp h.1.1 m' (by omega)
  · rw [map_mul, swap_Y, degree_C_mul X_ne_zero]
    exact h.1.2
  · intro P hP
    rw [evalEval_mul, h.2 P hP, mul_zero]

end

end St
end IndexK
