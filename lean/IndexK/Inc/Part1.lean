import IndexK.Defs

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace IncP

noncomputable section

variable {F : Type*} [Field F]

/-- Coefficientwise description of `PolLT`. -/
theorem mem_PolLT {A B : ℕ} {Q : F[X][Y]} :
    Q ∈ PolLT F A B ↔
      (∀ j, B ≤ j → Q.coeff j = 0) ∧ (∀ j k, A ≤ k → (Q.coeff j).coeff k = 0) := by
  unfold PolLT
  simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_iInf,
    Submodule.mem_comap, LinearMap.coe_restrictScalars, lcoeff_apply, mem_degreeLT,
    degree_lt_iff_coeff_zero]

/-- The coefficient of `x^k`, as a vector of `B` coefficients in `y`. -/
def lc (B k : ℕ) : F[X][Y] →ₗ[F] (Fin B → F) where
  toFun Q j := (Q.coeff j).coeff k
  map_add' Q R := by funext j; simp
  map_smul' c Q := by funext j; simp

theorem lc_apply (B k : ℕ) (Q : F[X][Y]) (j : Fin B) : lc B k Q j = (Q.coeff j).coeff k := rfl

/-- All coefficients in the box. -/
def co2 (A B : ℕ) : F[X][Y] →ₗ[F] (Fin B × Fin A → F) where
  toFun Q jk := (Q.coeff jk.1).coeff jk.2
  map_add' Q R := by funext j; simp
  map_smul' c Q := by funext j; simp

theorem genRank {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (P : Submodule F V) [FiniteDimensional F P] :
    Module.finrank F (P.map f) + Module.finrank F (P ⊓ LinearMap.ker f : Submodule F V) =
      Module.finrank F P := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e : (LinearMap.ker f).comap P.subtype = (P ⊓ LinearMap.ker f).comap P.subtype := by
    ext x; simp
  rw [e, (Submodule.comapSubtypeEquivOfLe (inf_le_left : P ⊓ LinearMap.ker f ≤ P)).finrank_eq]
    at h
  exact h

theorem co2_inj (A B : ℕ) (Q : F[X][Y]) (hQ : Q ∈ PolLT F A B) (h : co2 A B Q = 0) : Q = 0 := by
  rw [mem_PolLT] at hQ
  ext j k
  simp only [coeff_zero]
  by_cases hj : j < B
  · by_cases hk : k < A
    · exact congrFun h (⟨j, hj⟩, ⟨k, hk⟩)
    · exact hQ.2 j k (not_lt.1 hk)
  · rw [hQ.1 j (not_lt.1 hj)]; simp

instance instFinPolLT (A B : ℕ) : FiniteDimensional F (PolLT F A B) := by
  apply Module.Finite.of_injective ((co2 A B).domRestrict (PolLT F A B))
  intro x y h
  have h' : co2 A B (x : F[X][Y]) = co2 A B (y : F[X][Y]) := h
  have h0 : co2 A B ((x : F[X][Y]) - (y : F[X][Y])) = 0 := by rw [map_sub]; exact sub_eq_zero.2 h'
  have := co2_inj A B _ (sub_mem x.2 y.2) h0
  exact Subtype.ext (sub_eq_zero.1 this)

theorem co2_surj (A B : ℕ) : (PolLT F A B).map (co2 A B) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨∑ j : Fin B, monomial (j : ℕ) (∑ k : Fin A, monomial (k : ℕ) (f (j, k))), ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_PolLT]
    constructor
    · intro j hj
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [coeff_monomial_apply, if_neg (by have := j'.2; omega)]
    · intro j k hk
      rw [finsetSum_coeff, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [coeff_monomial_apply]
      split_ifs
      · rw [finsetSum_coeff]
        refine Finset.sum_eq_zero fun k' _ => ?_
        rw [coeff_monomial_apply, if_neg (by have := k'.2; omega)]
      · simp
  · funext ⟨j0, k0⟩
    show ((∑ j : Fin B, monomial (j : ℕ) (∑ k : Fin A, monomial (k : ℕ) (f (j, k)))).coeff
      (j0 : ℕ)).coeff (k0 : ℕ) = f (j0, k0)
    rw [finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single j0]
    · rw [coeff_monomial_apply, if_pos rfl, finsetSum_coeff, Finset.sum_eq_single k0]
      · rw [coeff_monomial_apply, if_pos rfl]
      · intro k' _ hk'
        rw [coeff_monomial_apply, if_neg (fun h => hk' (Fin.ext h.symm))]
      · simp
    · intro j' _ hj'
      rw [coeff_monomial_apply, if_neg (fun h => hj' (Fin.ext h.symm))]; simp
    · simp

theorem finrank_PolLT (A B : ℕ) : Module.finrank F (PolLT F A B) = A * B := by
  have h := genRank (co2 A B) (PolLT F A B)
  have hb : PolLT F A B ⊓ LinearMap.ker (co2 A B) = ⊥ := by
    rw [eq_bot_iff]
    rintro Q ⟨h1, h2⟩
    exact (Submodule.mem_bot F).2 (co2_inj A B Q h1 (LinearMap.mem_ker.1 h2))
  rw [hb, co2_surj, finrank_bot, finrank_top, add_zero] at h
  rw [← h]
  simp [mul_comm]

theorem mem_ker_evalMap {S : Finset (F × F)} {Q : F[X][Y]} :
    Q ∈ LinearMap.ker (evalMap S) ↔ ∀ P ∈ S, Q.evalEval P.1 P.2 = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h P hP; exact congrFun h ⟨P, hP⟩
  · intro h; funext P; exact h P.1 P.2

theorem mem_ILT {S : Finset (F × F)} {A B : ℕ} {Q : F[X][Y]} :
    Q ∈ ILT S A B ↔ Q ∈ PolLT F A B ∧ ∀ P ∈ S, Q.evalEval P.1 P.2 = 0 := by
  unfold ILT
  rw [Submodule.mem_inf, mem_ker_evalMap]

theorem mulX_PolLT {A B : ℕ} {Q : F[X][Y]} (h : Q ∈ PolLT F A B) :
    C X * Q ∈ PolLT F (A + 1) B := by
  rw [mem_PolLT] at h ⊢
  refine ⟨fun j hj => by rw [coeff_C_mul, h.1 j hj, mul_zero], fun j k hk => ?_⟩
  rw [coeff_C_mul]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [coeff_X_mul]
  exact h.2 j k (by omega)

theorem mulX_ILT {S : Finset (F × F)} {A B : ℕ} {Q : F[X][Y]} (h : Q ∈ ILT S A B) :
    C X * Q ∈ ILT S (A + 1) B := by
  rw [mem_ILT] at h ⊢
  exact ⟨mulX_PolLT h.1, fun P hP => by rw [evalEval_mul, h.2 P hP, mul_zero]⟩

theorem PolLT_inf_ker_lc (i B : ℕ) :
    PolLT F (i + 1) B ⊓ LinearMap.ker (lc B i) = PolLT F i B := by
  ext Q
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_PolLT, mem_PolLT]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun j k hk => ?_⟩
    rcases Nat.eq_or_lt_of_le hk with hk' | hk'
    · subst hk'
      by_cases hj : j < B
      · exact congrFun h3 ⟨j, hj⟩
      · rw [h1 j (not_lt.1 hj), coeff_zero]
    · exact h2 j k hk'
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun j k hk => h2 j k (by omega)⟩, funext fun j => h2 j i le_rfl⟩

theorem ILT_inf_ker_lc (S : Finset (F × F)) (i B : ℕ) :
    ILT S (i + 1) B ⊓ LinearMap.ker (lc B i) = ILT S i B := by
  unfold ILT
  rw [inf_right_comm, PolLT_inf_ker_lc]

theorem hLT_add_dimI (S : Finset (F × F)) (A B : ℕ) :
    hLT S A B + Module.finrank F (ILT S A B) = A * B := by
  have h := genRank (evalMap S) (PolLT F A B)
  rw [finrank_PolLT] at h
  exact h

theorem ILT_zero (S : Finset (F × F)) (B : ℕ) : ILT S 0 B = ⊥ := by
  rw [eq_bot_iff]
  intro Q hQ
  have h := mem_PolLT.1 (mem_ILT.1 hQ).1
  refine (Submodule.mem_bot F).2 ?_
  ext j k
  rw [h.2 j k (Nat.zero_le k)]; simp

theorem CC_smul (c : F) (Q : F[X][Y]) : C (C c) * Q = c • Q := by
  ext j k
  simp [coeff_C_mul]

theorem hLT_top_of {S : Finset (F × F)} {A B : ℕ}
    (h : (PolLT F A B).map (evalMap S) = ⊤) : hLT S A B = S.card := by
  unfold hLT
  rw [h, finrank_top]
  simp

end

end IncP
end IndexK
