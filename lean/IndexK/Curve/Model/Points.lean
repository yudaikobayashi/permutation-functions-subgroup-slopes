/-
Consequences of `IndexK.Curve.fiber` in the form used for the curve model:
the rational place over a root of the good fibre, and a place of the fibre at which
the base parameter has order one and the generator avoids given values.
-/
import IndexK.Curve.Model.Fiber

open scoped Polynomial IntermediateField

namespace IndexK
namespace Curve

section
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra (RatFunc F) K]
  [IsScalarTower F (RatFunc F) K]

theorem algebraMap_X_sub_C (a : F) :
    algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C a) =
      RatFunc.X - algebraMap F (RatFunc F) a := by
  rw [map_sub, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]

theorem algebraMap_algebraMap_X_sub_C (a : F) :
    algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C a)) =
      algebraMap (RatFunc F) K RatFunc.X - algebraMap F K a := by
  rw [algebraMap_X_sub_C, map_sub, ← IsScalarTower.algebraMap_apply F (RatFunc F) K]

theorem ord_adic_X_sub_C (a : F) :
    (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord
      (algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C a)) = 1 :=
  (TauCeti.Place.isUniformizer_iff_ord_eq_one _).mp
    (TauCeti.Place.isUniformizer_adicOfIrreducible (Polynomial.irreducible_X_sub_C a))

theorem X_sub_C_ne_zero' (a : F) :
    algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C a) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr
    (Polynomial.X_sub_C_ne_zero a)

variable [FiniteDimensional (RatFunc F) K]

/-- A rational place of `K` at which `X - a` vanishes lies over the place `X = a`. -/
theorem restrict_eq_of_valuation_lt_one (Q : TauCeti.Place F K) (hQ : Q.degree = 1) (a : F)
    (hv : Q.valuation (algebraMap (RatFunc F) K RatFunc.X - algebraMap F K a) < 1) :
    Q.restrict F (RatFunc F) =
      TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := by
  obtain ⟨P, hP⟩ : ∃ P : TauCeti.Place F (RatFunc F), P = Q.restrict F (RatFunc F) := ⟨_, rfl⟩
  rw [← hP]
  have hvP : P.valuation (RatFunc.X - algebraMap F (RatFunc F) a) < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have h1 := TauCeti.Place.valuation_algebraMap_restrict F (RatFunc F) Q
      (RatFunc.X - algebraMap F (RatFunc F) a)
    rw [map_sub, ← IsScalarTower.algebraMap_apply F (RatFunc F) K, ← hP] at h1
    rw [h1] at hv
    exact absurd (one_le_pow₀ hge) (not_le.mpr hv)
  have hdeg : P.degree = 1 := by
    have h1 := TauCeti.Place.degree_restrict_le F (RatFunc F) Q
    rw [← hP] at h1
    have h2 := TauCeti.Place.one_le_degree_of_isFunctionField P
      (TauCeti.IsFunctionField.ratFunc F)
    omega
  rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with hinf | ⟨a', ha'⟩
  · exfalso
    have hX : 1 < P.valuation (RatFunc.X : RatFunc F) :=
      TauCeti.Place.one_lt_valuation_X_iff_eq_infty.mpr hinf
    have ha1 : P.valuation (algebraMap F (RatFunc F) a) ≤ 1 :=
      P.mem_integers_iff.mp (P.algebraMap_mem_integers a)
    have hle : P.valuation (RatFunc.X : RatFunc F) ≤ 1 := by
      have h := P.valuation.map_add_le_max' (RatFunc.X - algebraMap F (RatFunc F) a)
        (algebraMap F (RatFunc F) a)
      rw [sub_add_cancel] at h
      exact h.trans (max_le hvP.le ha1)
    exact absurd hle (not_le.mpr hX)
  · have hv' : P.valuation (RatFunc.X - algebraMap F (RatFunc F) a') < 1 := by
      rw [ha', ← algebraMap_X_sub_C]
      exact (TauCeti.Place.valuation_lt_one_iff_ord_pos _ (X_sub_C_ne_zero' a')).mpr
        (by rw [ord_adic_X_sub_C]; exact one_pos)
    have haa : a = a' := P.eq_of_valuation_sub_lt_one hvP hv'
    rw [ha', haa]

/-- If `c` is a value of `y` at a place where `q(y)` vanishes, `q` monic irreducible over the
constants, then `q = X - c`. -/
theorem eq_X_sub_C_of_valuation_lt_one (R : TauCeti.Place F K) {y : K} {q : F[X]}
    (hqm : q.Monic) (hqi : Irreducible q)
    (hq : R.valuation (Polynomial.aeval y q) < 1) (c : F)
    (hc : R.valuation (y - algebraMap F K c) < 1) : q = Polynomial.X - Polynomial.C c := by
  have hyint : y ∈ R.integers :=
    R.mem_integers_of_aeval_mem_integers hqi.natDegree_pos.ne'
      (R.mem_integers_iff.mpr hq.le)
  have hdecomp := Polynomial.modByMonic_add_div q (Polynomial.X - Polynomial.C c)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdecomp
  set h := q /ₘ (Polynomial.X - Polynomial.C c) with hh
  have hev : algebraMap F K (q.eval c) =
      Polynomial.aeval y q - (y - algebraMap F K c) * Polynomial.aeval y h := by
    conv_rhs => rw [← hdecomp]
    simp [Polynomial.aeval_C]
  have hhint : R.valuation (Polynomial.aeval y h) ≤ 1 := by
    have hmem : Polynomial.aeval y h ∈ R.integers := by
      have h1 := R.coe_aeval_integers h ⟨y, hyint⟩
      have h2 : Polynomial.aeval y h =
          ((Polynomial.aeval (⟨y, hyint⟩ : R.integers) h : R.integers) : K) := h1.symm
      rw [h2]
      exact Subtype.property _
    exact R.mem_integers_iff.mp hmem
  have hmul : R.valuation ((y - algebraMap F K c) * Polynomial.aeval y h) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hhint) hc
  have hval : R.valuation (algebraMap F K (q.eval c)) < 1 := by
    rw [hev]
    exact lt_of_le_of_lt (R.valuation.map_sub _ _) (max_lt hq hmul)
  have hroot : q.eval c = 0 := by
    by_contra hne
    have hne' : algebraMap F K (q.eval c) ≠ 0 := (map_ne_zero _).mpr hne
    have := (R.valuation_lt_one_iff_ord_pos hne').mp hval
    rw [R.ord_algebraMap] at this
    exact lt_irrefl _ this
  have hdvd : Polynomial.X - Polynomial.C c ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
  exact (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C c) hqm
    ((Polynomial.irreducible_X_sub_C c).associated_of_dvd hqi hdvd)).symm

end

end Curve
end IndexK
