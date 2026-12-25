/-
The number of rational places of the curve at which the slope `(y - y₀) / (x - x₀)` is in the
subgroup `C` of index `k`: `|k n₁ - (q + 1)| ≤ errOne` (`count_one`).
-/
import IndexK.Curve.Count.Core
import IndexK.Curve.Defs

open TauCeti

open scoped Classical IntermediateField

namespace IndexK
namespace Curve

theorem genus_arith1 {g g₁ s k α β : ℕ} (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hk : 1 ≤ k)
    (hg : g ≤ (α - 1) * (β - 1)) (hs : s ≤ 2 * α + 2 * β)
    (h : 2 * (g₁ : ℤ) - 2 ≤ k * (2 * (g : ℤ) - 2) + (k - 1) * (s : ℤ)) :
    2 * (g₁ : ℤ) ≤ 2 * k * α * β - 2 * ((α : ℤ) + β) + 2 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hα1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hβ1
  simp only [Nat.add_sub_cancel_left] at hg
  have hg' : (g : ℤ) ≤ a * b := by exact_mod_cast hg
  have hs' : (s : ℤ) ≤ 2 * (1 + a) + 2 * (1 + b) := by exact_mod_cast hs
  have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℤ) ≤ (k : ℤ) - 1 := by
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    linarith
  have m1 := mul_le_mul_of_nonneg_left hg' hk0
  have m2 := mul_le_mul_of_nonneg_left hs' hk1
  push_cast
  nlinarith [m1, m2]

section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] {x y : K} {α β k : ℕ}

theorem count_one_aux {K₁ : Type} [Field K₁] [Algebra F K₁] [Algebra K K₁]
    [IsScalarTower F K K₁] [FiniteDimensional K K₁]
    (hK : IsFunctionField F K) (htx : Transcendental F x) (hty : Transcendental F y)
    (hβ : Module.finrank F⟮x⟯ K = β) (hα : Module.finrank F⟮y⟯ K = α)
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hg : genus F K ≤ (α - 1) * (β - 1)) (hk : 2 ≤ k)
    (x₀ y₀ : F) (C : Cover F K K₁ k (uOf x y x₀ y₀))
    (S : Finset (Place F K)) (hS : ∀ Q, Q ∈ S ↔ IsZP x y x₀ y₀ Q)
    (hgen : 2 * (genus F K₁ : ℤ) - 2 ≤
      k * (2 * (genus F K : ℤ) - 2) + (k - 1) * ∑ Q ∈ S, (Q.degree : ℤ)) :
    2 * (genus F K₁ : ℤ) ≤ 2 * k * α * β - 2 * ((α : ℤ) + β) + 2 ∧
    |(k : ℝ) * (Nat.card {Q : Place F K //
          Q.degree = 1 ∧ ¬ IsZP x y x₀ y₀ Q ∧ Res k (uOf x y x₀ y₀) Q} : ℝ) -
        ((Fintype.card F : ℝ) + 1)| ≤ errOne k α β (Real.sqrt (Fintype.card F)) := by
  have hbd := bd_zp hK htx hty hβ hα x₀ y₀
  have hsum : ∑ Q ∈ S, Q.degree ≤ 2 * α + 2 * β := hbd S (fun Q hQ => (hS Q).mp hQ)
  have hgen' : 2 * (genus F K₁ : ℤ) - 2 ≤
      k * (2 * (genus F K : ℤ) - 2) + (k - 1) * ((∑ Q ∈ S, Q.degree : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact hgen
  have hg1 := genus_arith1 hα1 hβ1 (by omega : 1 ≤ k) hg hsum hgen'
  refine ⟨hg1, ?_⟩
  have hBadc : (S.filter (fun Q => Q.degree = 1)).card ≤ 2 * α + 2 * β :=
    hbd.card _ (fun Q hQ => ⟨(hS Q).mp (Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2⟩)
  have hBad : ∀ Q : Place F K, Q.degree = 1 → Q ∉ S.filter (fun Q => Q.degree = 1) →
      ∃ c : F, c ≠ 0 ∧ Q.valuation (uOf x y x₀ y₀ - algebraMap F K c) < 1 := by
    intro Q hQ hb
    have hz : ¬ IsZP x y x₀ y₀ Q := fun hz => hb (Finset.mem_filter.mpr ⟨(hS Q).mpr hz, hQ⟩)
    obtain ⟨a, b, -, -, ha, hb', hu⟩ := exists_residue hQ hz
    exact ⟨_, div_ne_zero (sub_ne_zero.mpr hb') (sub_ne_zero.mpr ha), hu⟩
  have hcore := count_one_core hK C _ hBad
  have e : Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ S.filter (fun Q => Q.degree = 1) ∧
        Res k (uOf x y x₀ y₀) Q} =
      Nat.card {Q : Place F K //
        Q.degree = 1 ∧ ¬ IsZP x y x₀ y₀ Q ∧ Res k (uOf x y x₀ y₀) Q} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun Q =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun hz => h2 (Finset.mem_filter.mpr ⟨(hS Q).mpr hz, h1⟩), h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, fun hb => h2 ((hS Q).mp (Finset.mem_filter.mp hb).1), h3⟩⟩)
  rw [e, Nat.card_eq_fintype_card (α := F)] at hcore
  refine hcore.trans ?_
  have hs0 : (0 : ℝ) ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hg1R : 2 * (genus F K₁ : ℝ) ≤ 2 * k * α * β - 2 * ((α : ℝ) + β) + 2 := by
    exact_mod_cast hg1
  have hBR : ((S.filter (fun Q => Q.degree = 1)).card : ℝ) ≤ 2 * α + 2 * β := by
    exact_mod_cast hBadc
  have m1 := mul_le_mul_of_nonneg_right hg1R hs0
  have m2 := mul_le_mul_of_nonneg_left hBR hk0
  unfold errOne
  nlinarith [m1, m2]

/-- **One cover.**  `R` is a place at which `y - y₀` has a simple zero and `x - x₀` is a
unit. -/
theorem count_one (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K)
    (htx : Transcendental F x) (hty : Transcendental F y)
    (hβ : Module.finrank F⟮x⟯ K = β) (hα : Module.finrank F⟮y⟯ K = α)
    (hα1 : 1 ≤ α) (hβ1 : 1 ≤ β) (hg : genus F K ≤ (α - 1) * (β - 1)) (hk : 2 ≤ k)
    (hkq : k ∣ Fintype.card F - 1) (x₀ y₀ : F) (R : Place F K)
    (hR1 : R.ord (y - algebraMap F K y₀) = 1)
    (hR2 : R.valuation (x - algebraMap F K x₀) = 1) :
    |(k : ℝ) * (Nat.card {Q : Place F K //
          Q.degree = 1 ∧ ¬ IsZP x y x₀ y₀ Q ∧ Res k (uOf x y x₀ y₀) Q} : ℝ) -
        ((Fintype.card F : ℝ) + 1)| ≤ errOne k α β (Real.sqrt (Fintype.card F)) := by
  have hfin := finite_isZP hK htx hty x₀ y₀
  have hS : ∀ Q ∉ hfin.toFinset, Q.ord (uOf x y x₀ y₀) = 0 := fun Q hQ =>
    ord_eq_zero_of_val_eq_one (val_uOf_of_not_isZP (fun h => hQ (hfin.mem_toFinset.mpr h)))
  obtain ⟨K₁, i1, i2, i3, i4, i5, C, hgen⟩ := exists_cover hK hex k hk hkq (uOf x y x₀ y₀) R
    (ord_uOf_eq_one hR1 hR2) hfin.toFinset hS
  exact (count_one_aux hK htx hty hβ hα hα1 hβ1 hg hk x₀ y₀ C hfin.toFinset
    (fun Q => hfin.mem_toFinset) hgen).2

end

end Curve
end IndexK
