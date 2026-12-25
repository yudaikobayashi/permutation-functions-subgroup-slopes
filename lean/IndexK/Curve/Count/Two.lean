/-
The number of rational places of the curve at which the two slopes `(y - y₀) / (x - x₀)` and
`(y - y₁) / (x - x₁)` are in the subgroup `C` of index `k`:
`|k² n₂ - (q + 1)| ≤ errTwo` (`count_two`).
-/
import IndexK.Curve.Count.One

open TauCeti

open scoped Classical IntermediateField

namespace IndexK
namespace Curve

theorem genus_arith2 {g₁ g₂ s k α β : ℕ}
    (h1 : 2 * (g₁ : ℤ) ≤ 2 * k * α * β - 2 * ((α : ℤ) + β) + 2) (hk : 1 ≤ k)
    (hs : s ≤ k * (2 * α + 2 * β))
    (h : 2 * (g₂ : ℤ) - 2 ≤ k * (2 * (g₁ : ℤ) - 2) + (k - 1) * (s : ℤ)) :
    2 * (g₂ : ℤ) ≤ 2 * (k : ℤ) ^ 2 * α * β + (2 * (k : ℤ) ^ 2 - 4 * k) * ((α : ℤ) + β) + 2 := by
  have hs' : (s : ℤ) ≤ k * (2 * α + 2 * β) := by exact_mod_cast hs
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    linarith
  have m1 := mul_le_mul_of_nonneg_left h1 hk0
  have m2 := mul_le_mul_of_nonneg_left hs' hk1
  nlinarith [m1, m2]

theorem val_sub_const_eq_one {F K : Type*} [Field F] [Field K] [Algebra F K] {Q : Place F K}
    {t : K} {a b : F} (h : Q.valuation (t - algebraMap F K a) < 1) (hab : b ≠ a) :
    Q.valuation (t - algebraMap F K b) = 1 := by
  have e : t - algebraMap F K b = (t - algebraMap F K a) + algebraMap F K (a - b) := by
    rw [map_sub]
    ring
  have hc : Q.valuation (algebraMap F K (a - b)) ≤ 1 :=
    Q.mem_integers_iff.mp (Q.algebraMap_mem_integers _)
  refine le_antisymm ?_ (not_lt.mp fun h' => hab (Q.eq_of_valuation_sub_lt_one h' h))
  rw [e]
  exact Q.valuation.map_add_le h.le hc

section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] {x y : K} {α β k : ℕ}

theorem count_two_aux {K₁ K₂ : Type} [Field K₁] [Algebra F K₁] [Algebra K K₁]
    [IsScalarTower F K K₁] [FiniteDimensional K K₁] [Field K₂] [Algebra F K₂] [Algebra K₁ K₂]
    [IsScalarTower F K₁ K₂] [FiniteDimensional K₁ K₂]
    (hK : IsFunctionField F K) (htx : Transcendental F x) (hty : Transcendental F y)
    (hβ : Module.finrank F⟮x⟯ K = β) (hα : Module.finrank F⟮y⟯ K = α) (hk : 2 ≤ k)
    (x₀ y₀ x₁ y₁ : F) (C₁ : Cover F K K₁ k (uOf x y x₀ y₀))
    (C₂ : Cover F K₁ K₂ k (algebraMap K K₁ (uOf x y x₁ y₁)))
    (hg1 : 2 * (genus F K₁ : ℤ) ≤ 2 * k * α * β - 2 * ((α : ℤ) + β) + 2)
    (S' : Finset (Place F K₁)) (hS' : ∀ Q₁ ∈ S', IsZP x y x₁ y₁ (Q₁.restrict F K))
    (hgen : 2 * (genus F K₂ : ℤ) - 2 ≤
      k * (2 * (genus F K₁ : ℤ) - 2) + (k - 1) * ∑ Q ∈ S', (Q.degree : ℤ)) :
    |(k : ℝ) ^ 2 * (Nat.card {Q : Place F K // Q.degree = 1 ∧
          (¬ IsZP x y x₀ y₀ Q ∧ Res k (uOf x y x₀ y₀) Q) ∧
          (¬ IsZP x y x₁ y₁ Q ∧ Res k (uOf x y x₁ y₁) Q)} : ℝ) -
        ((Fintype.card F : ℝ) + 1)| ≤ errTwo k α β (Real.sqrt (Fintype.card F)) := by
  have hbd := bd_zp hK htx hty hβ hα x₁ y₁
  have hsum : ∑ Q ∈ S', Q.degree ≤ k * (2 * α + 2 * β) :=
    (C₁.deg S').trans (Nat.mul_le_mul_left k (hbd _ (fun Q hQ => by
      obtain ⟨Q₁, h1, rfl⟩ := Finset.mem_image.mp hQ
      exact hS' Q₁ h1)))
  have hgen' : 2 * (genus F K₂ : ℤ) - 2 ≤
      k * (2 * (genus F K₁ : ℤ) - 2) + (k - 1) * ((∑ Q ∈ S', Q.degree : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact hgen
  have hg2 := genus_arith2 hg1 (by omega : 1 ≤ k) hsum hgen'
  have hfin0 := finite_isZP hK htx hty x₀ y₀
  have hfin1 := finite_isZP hK htx hty x₁ y₁
  have hbd2 := bd_zp2 hK htx hty hβ hα x₀ y₀ x₁ y₁
  set Bad := (hfin0.toFinset ∪ hfin1.toFinset).filter (fun Q => Q.degree = 1) with hBaddef
  have hmem : ∀ Q : Place F K, Q ∈ Bad ↔
      (IsZP x y x₀ y₀ Q ∨ IsZP x y x₁ y₁ Q) ∧ Q.degree = 1 := by
    intro Q
    simp only [hBaddef, Finset.mem_filter, Finset.mem_union, Set.Finite.mem_toFinset,
      Set.mem_setOf_eq]
  have hBadc : Bad.card ≤ 3 * α + 3 * β := hbd2.card _ (fun Q hQ => (hmem Q).mp hQ)
  have hBad : ∀ Q : Place F K, Q.degree = 1 → Q ∉ Bad →
      (∃ c : F, c ≠ 0 ∧ Q.valuation (uOf x y x₀ y₀ - algebraMap F K c) < 1) ∧
      (∃ c : F, c ≠ 0 ∧ Q.valuation (uOf x y x₁ y₁ - algebraMap F K c) < 1) := by
    intro Q hQ hb
    have hz0 : ¬ IsZP x y x₀ y₀ Q := fun hz => hb ((hmem Q).mpr ⟨Or.inl hz, hQ⟩)
    have hz1 : ¬ IsZP x y x₁ y₁ Q := fun hz => hb ((hmem Q).mpr ⟨Or.inr hz, hQ⟩)
    obtain ⟨a, b, -, -, ha, hb', hu⟩ := exists_residue hQ hz0
    obtain ⟨a', b', -, -, ha', hb'', hu'⟩ := exists_residue hQ hz1
    exact ⟨⟨_, div_ne_zero (sub_ne_zero.mpr hb') (sub_ne_zero.mpr ha), hu⟩,
      ⟨_, div_ne_zero (sub_ne_zero.mpr hb'') (sub_ne_zero.mpr ha'), hu'⟩⟩
  have hcore := count_two_core hK C₁ C₂ Bad hBad
  have e : Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧
        Res k (uOf x y x₀ y₀) Q ∧ Res k (uOf x y x₁ y₁) Q} =
      Nat.card {Q : Place F K // Q.degree = 1 ∧
          (¬ IsZP x y x₀ y₀ Q ∧ Res k (uOf x y x₀ y₀) Q) ∧
          (¬ IsZP x y x₁ y₁ Q ∧ Res k (uOf x y x₁ y₁) Q)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun Q =>
      ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨fun hz => h2 ((hmem Q).mpr ⟨Or.inl hz, h1⟩), h3⟩,
          ⟨fun hz => h2 ((hmem Q).mpr ⟨Or.inr hz, h1⟩), h4⟩⟩,
        fun ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ =>
          ⟨h1, fun hb => ((hmem Q).mp hb).1.elim h2 h4, h3, h5⟩⟩)
  rw [e, Nat.card_eq_fintype_card (α := F)] at hcore
  push_cast at hcore
  refine hcore.trans ?_
  have hs0 : (0 : ℝ) ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  have hg2R : 2 * (genus F K₂ : ℝ) ≤
      2 * (k : ℝ) ^ 2 * α * β + (2 * (k : ℝ) ^ 2 - 4 * k) * ((α : ℝ) + β) + 2 := by
    exact_mod_cast hg2
  have hBR : (Bad.card : ℝ) ≤ 3 * α + 3 * β := by exact_mod_cast hBadc
  have m1 := mul_le_mul_of_nonneg_right hg2R hs0
  have m2 := mul_le_mul_of_nonneg_left hBR hk0
  unfold errTwo
  nlinarith [m1, m2]

theorem count_two_step {K₁ : Type} [Field K₁] [Algebra F K₁] [Algebra K K₁]
    [IsScalarTower F K K₁] [FiniteDimensional K K₁]
    (hK : IsFunctionField F K) (htx : Transcendental F x) (hty : Transcendental F y)
    (hβ : Module.finrank F⟮x⟯ K = β) (hα : Module.finrank F⟮y⟯ K = α) (hk : 2 ≤ k)
    (hkq : k ∣ Fintype.card F - 1)
    (x₀ y₀ x₁ y₁ : F) (hy : y₀ ≠ y₁) (C₁ : Cover F K K₁ k (uOf x y x₀ y₀))
    (hg1 : 2 * (genus F K₁ : ℤ) ≤ 2 * k * α * β - 2 * ((α : ℤ) + β) + 2)
    (R' : Place F K) (h1 : R'.ord (y - algebraMap F K y₁) = 1)
    (h2 : R'.valuation (x - algebraMap F K x₁) = 1)
    (h3 : R'.valuation (x - algebraMap F K x₀) = 1) :
    |(k : ℝ) ^ 2 * (Nat.card {Q : Place F K // Q.degree = 1 ∧
          (¬ IsZP x y x₀ y₀ Q ∧ Res k (uOf x y x₀ y₀) Q) ∧
          (¬ IsZP x y x₁ y₁ Q ∧ Res k (uOf x y x₁ y₁) Q)} : ℝ) -
        ((Fintype.card F : ℝ) + 1)| ≤ errTwo k α β (Real.sqrt (Fintype.card F)) := by
  obtain ⟨R₁, hR₁⟩ := exists_restrict_eq (K' := K₁) hK R'
  have hvy : R'.valuation (y - algebraMap F K y₀) = 1 :=
    val_sub_const_eq_one (val_lt_one_of_ord_eq_one h1) hy
  have hu0 : (R₁.restrict F K).ord (uOf x y x₀ y₀) = 0 := by
    rw [hR₁]
    exact ord_eq_zero_of_val_eq_one (val_uOf_of_eq_one h3 hvy)
  have hR₁1 : R₁.ord (algebraMap K K₁ (uOf x y x₁ y₁)) = 1 := by
    rw [C₁.unr R₁ hu0, hR₁]
    exact ord_uOf_eq_one h1 h2
  have hfin' : {Q₁ : Place F K₁ | IsZP x y x₁ y₁ (Q₁.restrict F K)}.Finite :=
    ((finite_isZP hK htx hty x₁ y₁).biUnion
      (fun Q _ => finite_fibre (K' := K₁) Q)).subset
      (fun Q₁ h => Set.mem_biUnion (x := Q₁.restrict F K) h rfl)
  have hS' : ∀ Q₁ ∉ hfin'.toFinset, Q₁.ord (algebraMap K K₁ (uOf x y x₁ y₁)) = 0 :=
    fun Q₁ hQ₁ => ord_eq_zero_of_val_eq_one ((valuation_algebraMap_eq_one_iff Q₁ _).mpr
      (val_uOf_of_not_isZP (fun h => hQ₁ (hfin'.mem_toFinset.mpr h))))
  obtain ⟨K₂, j1, j2, j3, j4, j5, C₂, hgen⟩ := exists_cover C₁.ff C₁.ex k hk hkq
    (algebraMap K K₁ (uOf x y x₁ y₁)) R₁ hR₁1 hfin'.toFinset hS'
  exact count_two_aux hK htx hty hβ hα hk x₀ y₀ x₁ y₁ C₁ C₂ hg1 hfin'.toFinset
    (fun Q₁ h => hfin'.mem_toFinset.mp h) hgen

/-- **Two covers.**  `R` is a place at which `y - y₀` has a simple zero and `x - x₀` is a
unit; `R'` is a place at which `y - y₁` has a simple zero and `x - x₁`, `x - x₀` are units. -/
theorem count_two (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K)
    (htx : Transcendental F x) (hty : Transcendental F y)
    (hβ : Module.finrank F⟮x⟯ K = β) (hα : Module.finrank F⟮y⟯ K = α)
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hg : genus F K ≤ (α - 1) * (β - 1)) (hk : 2 ≤ k)
    (hkq : k ∣ Fintype.card F - 1) (x₀ y₀ x₁ y₁ : F) (hy : y₀ ≠ y₁) (R : Place F K)
    (hR1 : R.ord (y - algebraMap F K y₀) = 1)
    (hR2 : R.valuation (x - algebraMap F K x₀) = 1)
    (R' : Place F K) (h1 : R'.ord (y - algebraMap F K y₁) = 1)
    (h2 : R'.valuation (x - algebraMap F K x₁) = 1)
    (h3 : R'.valuation (x - algebraMap F K x₀) = 1) :
    |(k : ℝ) ^ 2 * (Nat.card {Q : Place F K // Q.degree = 1 ∧
          (¬ IsZP x y x₀ y₀ Q ∧ Res k (uOf x y x₀ y₀) Q) ∧
          (¬ IsZP x y x₁ y₁ Q ∧ Res k (uOf x y x₁ y₁) Q)} : ℝ) -
        ((Fintype.card F : ℝ) + 1)| ≤ errTwo k α β (Real.sqrt (Fintype.card F)) := by
  have hfin := finite_isZP hK htx hty x₀ y₀
  have hS : ∀ Q ∉ hfin.toFinset, Q.ord (uOf x y x₀ y₀) = 0 := fun Q hQ =>
    ord_eq_zero_of_val_eq_one (val_uOf_of_not_isZP (fun h => hQ (hfin.mem_toFinset.mpr h)))
  obtain ⟨K₁, i1, i2, i3, i4, i5, C, hgen⟩ := exists_cover hK hex k hk hkq (uOf x y x₀ y₀) R
    (ord_uOf_eq_one hR1 hR2) hfin.toFinset hS
  have hg1 := (count_one_aux hK htx hty hβ hα hα1 hβ1 hg hk x₀ y₀ C hfin.toFinset
    (fun Q => hfin.mem_toFinset) hgen).1
  exact count_two_step hK htx hty hβ hα hk hkq x₀ y₀ x₁ y₁ hy C hg1 R' h1 h2 h3

end

end Curve
end IndexK
