/-
Auxiliary lemmas for Proposition 17 (`PropS`): membership in `PolLT`, monotonicity of `hLT`,
exchange of coordinates, the dimension count `ILT = ⊥ → A * B ≤ hLT`, and two elementary
facts on sequences of natural numbers.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace PS

noncomputable section

variable {F : Type*} [Field F]

/-! ## Membership in `PolLT` -/

theorem mem_PolLT {A B : ℕ} {Q : F[X][Y]} :
    Q ∈ PolLT F A B ↔ ∀ i j, (A ≤ i ∨ B ≤ j) → (Q.coeff j).coeff i = 0 := by
  have key : Q ∈ PolLT F A B ↔
      (Q ∈ Polynomial.degreeLT F[X] B ∧ ∀ j, Q.coeff j ∈ Polynomial.degreeLT F A) := by
    unfold PolLT
    rw [Submodule.mem_inf, Submodule.mem_iInf, Submodule.restrictScalars_mem]
    exact Iff.rfl
  rw [key]
  simp only [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  constructor
  · rintro ⟨h1, h2⟩ i j (h | h)
    · exact h2 j i h
    · rw [h1 j h, Polynomial.coeff_zero]
  · intro h
    refine ⟨fun j hj => ?_, fun j i hi => h i j (Or.inl hi)⟩
    ext i
    rw [h i j (Or.inr hj), Polynomial.coeff_zero]

theorem PolLT_mono {A A' B B' : ℕ} (hA : A ≤ A') (hB : B ≤ B') :
    PolLT F A B ≤ PolLT F A' B' := fun _ hQ =>
  mem_PolLT.2 fun i j h => mem_PolLT.1 hQ i j (h.imp (le_trans hA) (le_trans hB))

theorem PolLT_zero_left (B : ℕ) : PolLT F 0 B = ⊥ := by
  rw [eq_bot_iff]
  intro Q hQ
  rw [Submodule.mem_bot]
  ext j i
  rw [mem_PolLT.1 hQ i j (Or.inl (Nat.zero_le _)), Polynomial.coeff_zero, Polynomial.coeff_zero]

theorem hLT_mono (S : Finset (F × F)) {A A' B B' : ℕ} (hA : A ≤ A') (hB : B ≤ B') :
    hLT S A B ≤ hLT S A' B' :=
  Submodule.finrank_mono (Submodule.map_mono (PolLT_mono hA hB))

theorem hLT_zero_left (S : Finset (F × F)) (B : ℕ) : hLT S 0 B = 0 := by
  unfold hLT
  rw [PolLT_zero_left, Submodule.map_bot, finrank_bot]

/-! ## Exchange of the coordinates -/

theorem evalEval_swap (Q : F[X][Y]) (x y : F) : (swap Q).evalEval x y = Q.evalEval y x :=
  (congrFun (coe_aevalAeval_eq_evalEval (A := F) x y) (swap Q)).symm.trans
    ((Bivariate.aevalAeval_swap x y Q).trans (congrFun (coe_aevalAeval_eq_evalEval (A := F) y x) Q))

theorem coeff_coeff_swap (Q : F[X][Y]) (i j : ℕ) :
    ((swap Q).coeff i).coeff j = (Q.coeff j).coeff i := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, coeff_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, coeff_add, coeff_add, coeff_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h1 : m = i <;> by_cases h2 : n = j <;> simp [coeff_monomial, h1, h2]

theorem map_swap_PolLT (A B : ℕ) :
    (PolLT F A B).map (swap (R := F)).toLinearMap = PolLT F B A := by
  apply le_antisymm
  · rintro _ ⟨Q, hQ, rfl⟩
    refine mem_PolLT.2 fun i j h => ?_
    show ((swap Q).coeff j).coeff i = 0
    rw [coeff_coeff_swap]
    exact mem_PolLT.1 hQ j i h.symm
  · intro Q hQ
    refine ⟨swap Q, mem_PolLT.2 fun i j h => ?_, Bivariate.swap_swap_apply Q⟩
    rw [coeff_coeff_swap]
    exact mem_PolLT.1 hQ j i h.symm

theorem mem_swapSet {S : Finset (F × F)} {P : F × F} : P ∈ swapSet S ↔ (P.2, P.1) ∈ S := by
  unfold swapSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨(P.2, P.1), h, rfl⟩

theorem card_swapSet (S : Finset (F × F)) : (swapSet S).card = S.card :=
  Finset.card_map _

theorem XInj_swapSet {S : Finset (F × F)} (h : YInj S) : XInj (swapSet S) := by
  intro P hP Q hQ hPQ
  have h0 : ((P.2, P.1) : F × F) = (Q.2, Q.1) :=
    h _ (mem_swapSet.1 hP) _ (mem_swapSet.1 hQ) hPQ
  exact Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)

theorem YInj_swapSet {S : Finset (F × F)} (h : XInj S) : YInj (swapSet S) := by
  intro P hP Q hQ hPQ
  have h0 : ((P.2, P.1) : F × F) = (Q.2, Q.1) :=
    h _ (mem_swapSet.1 hP) _ (mem_swapSet.1 hQ) hPQ
  exact Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)

theorem hLT_swapSet (S : Finset (F × F)) (A B : ℕ) : hLT (swapSet S) A B = hLT S B A := by
  let f : S → swapSet S := fun P => ⟨(P.1.2, P.1.1), mem_swapSet.2 P.2⟩
  have hf : Function.Surjective f := fun Q =>
    ⟨⟨(Q.1.2, Q.1.1), mem_swapSet.1 Q.2⟩, Subtype.ext rfl⟩
  have hτ : Function.Injective (LinearMap.funLeft F F f) :=
    LinearMap.funLeft_injective_of_surjective F F f hf
  have hcomp : (evalMap S) ∘ₗ (swap (R := F)).toLinearMap =
      (LinearMap.funLeft F F f) ∘ₗ evalMap (swapSet S) := by
    refine LinearMap.ext fun Q => funext fun P => ?_
    show (swap Q).evalEval P.1.1 P.1.2 = Q.evalEval P.1.2 P.1.1
    exact evalEval_swap Q _ _
  unfold hLT
  rw [← map_swap_PolLT A B, ← Submodule.map_comp, hcomp, Submodule.map_comp]
  exact (Submodule.equivMapOfInjective _ hτ _).finrank_eq

/-! ## The dimension count -/

/-- The polynomial with prescribed coefficients `c (i, j)` of `x^i y^j`, `i < A`, `j < B`. -/
def phi (F : Type*) [Field F] (A B : ℕ) : (Fin A × Fin B → F) →ₗ[F] F[X][Y] where
  toFun c := ∑ ij : Fin A × Fin B, monomial (ij.2 : ℕ) (monomial (ij.1 : ℕ) (c ij))
  map_add' c d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Pi.add_apply, map_add, map_add]
  map_smul' r c := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Pi.smul_apply, RingHom.id_apply, Polynomial.smul_monomial, Polynomial.smul_monomial]

theorem phi_apply (A B : ℕ) (c : Fin A × Fin B → F) :
    phi F A B c = ∑ ij : Fin A × Fin B, monomial (ij.2 : ℕ) (monomial (ij.1 : ℕ) (c ij)) := rfl

theorem coeff_coeff_mm (m n i j : ℕ) (r : F) :
    ((monomial n (monomial m r) : F[X][Y]).coeff j).coeff i = if n = j ∧ m = i then r else 0 := by
  by_cases h1 : m = i <;> by_cases h2 : n = j <;> simp [coeff_monomial, h1, h2]

theorem phi_mem (A B : ℕ) (c : Fin A × Fin B → F) : phi F A B c ∈ PolLT F A B := by
  rw [phi_apply]
  refine Submodule.sum_mem _ fun ij _ => mem_PolLT.2 fun i j h => ?_
  have h1 := ij.1.2
  have h2 := ij.2.2
  have hn : ¬((ij.2 : ℕ) = j ∧ (ij.1 : ℕ) = i) := by omega
  rw [coeff_coeff_mm, if_neg hn]

theorem coeff_phi (A B : ℕ) (c : Fin A × Fin B → F) (i : Fin A) (j : Fin B) :
    ((phi F A B c).coeff (j : ℕ)).coeff (i : ℕ) = c (i, j) := by
  rw [phi_apply, finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single (i, j)]
  · show ((monomial (j : ℕ) (monomial (i : ℕ) (c (i, j))) : F[X][Y]).coeff j).coeff i = c (i, j)
    rw [coeff_coeff_mm, if_pos ⟨rfl, rfl⟩]
  · rintro ⟨i', j'⟩ - hne
    have hn : ¬((j' : ℕ) = j ∧ (i' : ℕ) = i) := fun h =>
      hne (Prod.ext (Fin.ext h.2) (Fin.ext h.1))
    show ((monomial (j' : ℕ) (monomial (i' : ℕ) (c (i', j'))) : F[X][Y]).coeff j).coeff i = 0
    rw [coeff_coeff_mm, if_neg hn]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- If no non-zero polynomial of `PolLT A B` vanishes on `S`, then `hLT S A B ≥ A B`. -/
theorem le_hLT_of_ILT_eq_bot (S : Finset (F × F)) (A B : ℕ) (h : ILT S A B = ⊥) :
    A * B ≤ hLT S A B := by
  have hinj : Function.Injective ((evalMap S) ∘ₗ phi F A B) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hmem : phi F A B c ∈ ILT S A B := ⟨phi_mem A B c, LinearMap.mem_ker.2 hc⟩
    rw [h, Submodule.mem_bot] at hmem
    funext ij
    have h1 := coeff_phi A B c ij.1 ij.2
    rw [hmem, coeff_zero, coeff_zero] at h1
    exact h1.symm
  have h1 := LinearMap.finrank_range_of_inj hinj
  have h2 : LinearMap.range ((evalMap S) ∘ₗ phi F A B) ≤ (PolLT F A B).map (evalMap S) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨phi F A B c, phi_mem A B c, rfl⟩
  have h3 := Submodule.finrank_mono h2
  have h4 : Module.finrank F (Fin A × Fin B → F) = A * B := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [h1, h4] at h3
  exact h3

theorem ILT_ne_bot_of_hLT_lt (S : Finset (F × F)) (A B : ℕ) (h : hLT S A B < A * B) :
    ILT S A B ≠ ⊥ := fun h0 => absurd (le_hLT_of_ILT_eq_bot S A B h0) (not_le.2 h)

/-! ## Two facts on sequences -/

theorem concave_bound (f : ℕ → ℕ) (h0 : f 0 = 0) (hc : ∀ i, f (i + 2) + f i ≤ 2 * f (i + 1))
    (n : ℕ) : (n + 1) * (f (n + 1) - f n) ≤ f (n + 1) := by
  have key : ∀ n : ℕ, ((n : ℤ) + 1) * ((f (n + 1) : ℤ) - f n) ≤ f (n + 1) := by
    intro n
    induction n with
    | zero => rw [h0]; simp
    | succ n ih =>
      have h1 : (f (n + 2) : ℤ) + f n ≤ 2 * f (n + 1) := by exact_mod_cast hc n
      have h2 : (f (n + 2) : ℤ) - f (n + 1) ≤ f (n + 1) - f n := by linarith
      have h3 : ((n : ℤ) + 1) * ((f (n + 2) : ℤ) - f (n + 1)) ≤
          ((n : ℤ) + 1) * ((f (n + 1) : ℤ) - f n) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (((n + 1 : ℕ) : ℤ) + 1) * ((f (n + 1 + 1) : ℤ) - f (n + 1)) =
          ((n : ℤ) + 1) * ((f (n + 2) : ℤ) - f (n + 1)) + ((f (n + 2) : ℤ) - f (n + 1)) := by
        push_cast; ring
      rw [h4]
      show _ ≤ (f (n + 2) : ℤ)
      linarith
  by_cases h : f n ≤ f (n + 1)
  · have := key n
    zify [h]
    exact this
  · have h' : f (n + 1) - f n = 0 := by omega
    rw [h', Nat.mul_zero]
    exact Nat.zero_le _

theorem exists_eq_step (g : ℕ → ℕ) (m k : ℕ) (hk : g m < k)
    (hmono : ∀ j < k, g (m + j + 1) ≤ g (m + j)) : ∃ j < k, g (m + j + 1) = g (m + j) := by
  by_contra hne
  push Not at hne
  have key : ∀ j ≤ k, g (m + j) + j ≤ g m := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hmono j (by omega)
      have h3 := hne j (by omega)
      show g (m + j + 1) + (j + 1) ≤ g m
      omega
  have := key k le_rfl
  omega

end

end PS
end IndexK
