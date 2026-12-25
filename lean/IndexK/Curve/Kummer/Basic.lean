/-
Generic facts on places of a finite extension `K' / K` of function fields with the same
constant field `F`, and the bound for the degrees of the zeros and poles of a function.

The lemma `card_rational_fibre_le` is the private lemma `card_places_over_le_finrank` of
`PaperLib/AlgebraicGeometry/LangWeilHypersurface/PlaneCurveBound.lean`
(google-deepmind/formal-papers, Apache-2.0), with a general base field instead of `RatFunc`.
-/
import Mathlib
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Zeros

open TauCeti

open scoped IntermediateField

namespace IndexK
namespace Curve

section Extension

variable {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
  [Algebra K K'] [IsScalarTower F K K'] [FiniteDimensional K K']

theorem valuation_algebraMap_lt_one_iff (Q' : Place F K') (f : K) :
    Q'.valuation (algebraMap K K' f) < 1 ↔ (Q'.restrict F K).valuation f < 1 := by
  rw [Place.valuation_algebraMap_restrict F K Q' f]
  exact pow_lt_one_iff (Place.ramificationIdx_pos K Q').ne'

theorem valuation_algebraMap_le_one_iff (Q' : Place F K') (f : K) :
    Q'.valuation (algebraMap K K' f) ≤ 1 ↔ (Q'.restrict F K).valuation f ≤ 1 := by
  rw [Place.valuation_algebraMap_restrict F K Q' f]
  exact pow_le_one_iff (Place.ramificationIdx_pos K Q').ne'

theorem valuation_algebraMap_eq_one_iff (Q' : Place F K') (f : K) :
    Q'.valuation (algebraMap K K' f) = 1 ↔ (Q'.restrict F K).valuation f = 1 := by
  rw [Place.valuation_algebraMap_restrict F K Q' f]
  have hne := (Place.ramificationIdx_pos K Q').ne'
  constructor
  · intro h
    exact le_antisymm ((pow_le_one_iff hne).mp h.le)
      (not_lt.mp fun hlt => absurd h ((pow_lt_one_iff hne).mpr hlt).ne)
  · intro h
    rw [h, one_pow]

/-- A rational place lies over a rational place, with relative degree one. -/
theorem degree_restrict_eq_one {Q' : Place F K'} (h : Q'.degree = 1) :
    (Q'.restrict F K).degree = 1 ∧ Place.relativeDegree F K Q' = 1 := by
  have h1 := Place.degree_eq_degree_restrict_mul_relativeDegree F K Q'
  rw [h] at h1
  exact ⟨Nat.dvd_one.mp (Dvd.intro _ h1.symm), Nat.dvd_one.mp (Dvd.intro_left _ h1.symm)⟩

/-- Every place has a place above it. -/
theorem exists_restrict_eq (hK : IsFunctionField F K) (Q : Place F K) :
    ∃ Q' : Place F K', Q'.restrict F K = Q :=
  Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K') hK hK.finite_extension Q

/-- The fibre of `restrict` is finite. -/
theorem finite_fibre (Q : Place F K) : {Q' : Place F K' | Q'.restrict F K = Q}.Finite :=
  Place.finite_setOf_restrict_eq F K Q

/-- At most `[K' : K]` rational places lie over a place. -/
theorem card_rational_fibre_le (Q : Place F K) :
    Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} ≤ Module.finrank K K' := by
  classical
  have hfin : ({Q' : Place F K' | Q'.restrict F K = Q}).Finite := finite_fibre Q
  have hfin1 : ({Q' : Place F K' | Q'.degree = 1 ∧ Q'.restrict F K = Q}).Finite :=
    hfin.subset fun Q' hQ' ↦ hQ'.2
  change Nat.card ({Q' : Place F K' | Q'.degree = 1 ∧ Q'.restrict F K = Q}) ≤ _
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin1]
  have hle := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F K Q
    hfin1.toFinset fun Q' hQ' ↦ (hfin1.mem_toFinset.mp hQ').2
  calc hfin1.toFinset.card
      = ∑ _Q' ∈ hfin1.toFinset, 1 := by simp
    _ ≤ ∑ Q' ∈ hfin1.toFinset,
          Place.ramificationIdx K Q' * Place.relativeDegree F K Q' :=
        Finset.sum_le_sum fun Q' _ ↦
          Nat.mul_le_mul (Place.ramificationIdx_pos K Q') (Place.one_le_relativeDegree F K Q')
    _ ≤ Module.finrank K K' := hle

open scoped Classical in
/-- The degrees of finitely many places of `K'` add up to at most `[K' : K]` times the degrees
of the places below. -/
theorem sum_degree_le (T : Finset (Place F K')) :
    ∑ Q' ∈ T, Q'.degree ≤
      Module.finrank K K' * ∑ Q ∈ T.image (fun Q' => Q'.restrict F K), Q.degree := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q' : Place F K' => Q'.restrict F K)
    (t := T.image (fun Q' => Q'.restrict F K)) (fun x hx => Finset.mem_image_of_mem _ hx),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun Q _ => ?_
  have hle := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F K Q
    (T.filter fun Q' => Q'.restrict F K = Q) (fun Q' h => (Finset.mem_filter.mp h).2)
  calc ∑ Q' ∈ T.filter (fun Q' => Q'.restrict F K = Q), Q'.degree
      = ∑ Q' ∈ T.filter (fun Q' => Q'.restrict F K = Q),
          Q.degree * Place.relativeDegree F K Q' :=
        Finset.sum_congr rfl fun Q' h => by
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree F K Q',
            (Finset.mem_filter.mp h).2]
    _ = Q.degree * ∑ Q' ∈ T.filter (fun Q' => Q'.restrict F K = Q),
          Place.relativeDegree F K Q' := (Finset.mul_sum _ _ _).symm
    _ ≤ Q.degree * ∑ Q' ∈ T.filter (fun Q' => Q'.restrict F K = Q),
          Place.ramificationIdx K Q' * Place.relativeDegree F K Q' :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun Q' _ =>
          Nat.le_mul_of_pos_left _ (Place.ramificationIdx_pos K Q'))
    _ ≤ Q.degree * Module.finrank K K' := Nat.mul_le_mul_left _ hle
    _ = Module.finrank K K' * Q.degree := mul_comm _ _

end Extension

section Zeros

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem one_lt_valuation_iff_ord_neg (Q : Place F L) (t : L) :
    1 < Q.valuation t ↔ Q.ord t < 0 := by
  rw [← not_le, ← Place.mem_integers_iff, Place.mem_integers_iff_ord_nonneg, not_le]

/-- The zeros of a nonzero function are finite in number. -/
theorem finite_zeros (hL : IsFunctionField F L) {t : L} (ht : t ≠ 0) :
    {Q : Place F L | Q.valuation t < 1}.Finite := by
  refine (Place.finite_setOf_ord_pos hL t).subset fun Q hQ => ?_
  exact (Q.valuation_lt_one_iff_ord_pos ht).mp hQ

/-- The poles of a function are finite in number. -/
theorem finite_poles (hL : IsFunctionField F L) (t : L) :
    {Q : Place F L | 1 < Q.valuation t}.Finite := by
  refine (Place.finite_setOf_ord_neg hL t).subset fun Q hQ => ?_
  exact (one_lt_valuation_iff_ord_neg Q t).mp hQ

/-- The zeros of `t` have total degree at most `[L : F(t)]`. -/
theorem sum_degree_zeros_le (hL : IsFunctionField F L) {t : L} (ht : Transcendental F t)
    (T : Finset (Place F L)) (hT : ∀ Q ∈ T, Q.valuation t < 1) :
    ∑ Q ∈ T, Q.degree ≤ Module.finrank F⟮t⟯ L := by
  have := hL.finiteDimensional_adjoin ht
  have t0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hpos : ∀ Q ∈ T, 0 < Q.ord t := fun Q h => (Q.valuation_lt_one_iff_ord_pos t0).mp (hT Q h)
  have key := Place.sum_ord_mul_degree_le_finrank (S := T) hpos
  have h2 : (∑ Q ∈ T, (Q.degree : ℤ)) ≤ ∑ Q ∈ T, Q.ord t * (Q.degree : ℤ) :=
    Finset.sum_le_sum fun Q h =>
      le_mul_of_one_le_left (Nat.cast_nonneg _) (hpos Q h)
  exact_mod_cast h2.trans key

theorem adjoin_inv_eq (t : L) : F⟮t⁻¹⟯ = F⟮t⟯ := by
  refine le_antisymm ?_ ?_
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t))
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹))

/-- The poles of `t` have total degree at most `[L : F(t)]`. -/
theorem sum_degree_poles_le (hL : IsFunctionField F L) {t : L} (ht : Transcendental F t)
    (T : Finset (Place F L)) (hT : ∀ Q ∈ T, 1 < Q.valuation t) :
    ∑ Q ∈ T, Q.degree ≤ Module.finrank F⟮t⟯ L := by
  have ht' : Transcendental F t⁻¹ := fun h => ht (by simpa using h.inv)
  have h := sum_degree_zeros_le hL ht' T (fun Q hQ => by
    have t0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
    rw [Q.valuation_lt_one_iff_ord_pos (inv_ne_zero t0), Place.ord_inv]
    have := (one_lt_valuation_iff_ord_neg Q t).mp (hT Q hQ)
    omega)
  rwa [adjoin_inv_eq] at h

end Zeros

end Curve
end IndexK

#print axioms IndexK.Curve.sum_degree_le
#print axioms IndexK.Curve.sum_degree_poles_le
