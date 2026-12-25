/-
Covers of a function field over a finite field: the data of a Kummer cover (`Cover`), and the
number of rational places of one cover and of a tower of two covers in terms of residues
(`count_one_core`, `count_two_core`), with the Hasse–Weil bound of
`TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt` (PaperLib).
-/
import IndexK.Curve.Kummer
import IndexK.Curve.Count.Pts
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil

open TauCeti

open scoped Classical

namespace IndexK
namespace Curve

/-- The properties of a Kummer cover `K'` of `K` used for counting (items of
`exists_kummer`). -/
structure Cover (F K K' : Type) [Field F] [Fintype F] [Field K] [Algebra F K] [Field K']
    [Algebra F K'] [Algebra K K'] [IsScalarTower F K K'] [FiniteDimensional K K']
    (k : ℕ) (u : K) : Prop where
  ff : IsFunctionField F K'
  ex : IsIntegrallyClosedIn F K'
  rat : ∀ Q' : Place F K', Q'.degree = 1 → (Q'.restrict F K).degree = 1
  le : ∀ Q : Place F K,
    Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} ≤ k
  eq : ∀ (Q : Place F K) (c : F), Q.degree = 1 → c ≠ 0 →
    Q.valuation (u - algebraMap F K c) < 1 →
    Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} =
      if c ^ ((Fintype.card F - 1) / k) = 1 then k else 0
  unr : ∀ Q' : Place F K', (Q'.restrict F K).ord u = 0 → ∀ f : K,
    Q'.ord (algebraMap K K' f) = (Q'.restrict F K).ord f
  deg : ∀ T : Finset (Place F K'), ∑ Q' ∈ T, Q'.degree ≤
    k * ∑ Q ∈ T.image (fun Q' => Q'.restrict F K), Q.degree

theorem exists_cover {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K)
    (k : ℕ) (hk : 2 ≤ k) (hkq : k ∣ Fintype.card F - 1) (u : K) (R : Place F K)
    (hR : R.ord u = 1) (S : Finset (Place F K)) (hS : ∀ Q ∉ S, Q.ord u = 0) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra F K') (_ : Algebra K K')
      (_ : IsScalarTower F K K') (_ : FiniteDimensional K K'),
      Cover F K K' k u ∧
      (2 * (genus F K' : ℤ) - 2 ≤
        k * (2 * (genus F K : ℤ) - 2) + (k - 1) * ∑ Q ∈ S, (Q.degree : ℤ)) := by
  obtain ⟨K', i1, i2, i3, i4, i5, h1, h2, -, h4, h5, h6, h7, h8, h9⟩ :=
    exists_kummer hK hex k hk hkq u R hR S hS
  exact ⟨K', i1, i2, i3, i4, i5, ⟨h1, h2, h5, h6, h7, h8, h9⟩, h4⟩

/-- The rational places, as a finset. -/
noncomputable def ratPlaces {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (hK : IsFunctionField F K) : Finset (Place F K) :=
  ((Place.finite_setOf_degree_le hK 1).toFinset).filter (fun Q => Q.degree = 1)

theorem mem_ratPlaces {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {hK : IsFunctionField F K} {Q : Place F K} : Q ∈ ratPlaces hK ↔ Q.degree = 1 := by
  unfold ratPlaces
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨le_of_eq h, h⟩⟩

theorem count_real {N n m B : ℕ} {q1 G : ℝ} (h1 : m * n ≤ N) (h2 : N ≤ m * n + m * B)
    (hN : |(N : ℝ) - q1| ≤ G) : |(m : ℝ) * n - q1| ≤ G + m * B := by
  have h1' : (m : ℝ) * n ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) ≤ m * n + m * B := by exact_mod_cast h2
  rw [abs_le] at hN ⊢
  constructor <;> linarith [hN.1, hN.2]

section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- The residue of `u` at `Q` is in the subgroup `C` of index `k`. -/
def Res (k : ℕ) (u : K) (Q : Place F K) : Prop :=
  ∃ c : F, c ^ ((Fintype.card F - 1) / k) = 1 ∧ Q.valuation (u - algebraMap F K c) < 1

theorem res_if {k : ℕ} {u : K} {Q : Place F K} {c : F}
    (hc : Q.valuation (u - algebraMap F K c) < 1) :
    (if c ^ ((Fintype.card F - 1) / k) = 1 then k else 0) = if Res k u Q then k else 0 :=
  if_congr ⟨fun h => by unfold Res; exact ⟨c, h, hc⟩, fun h => by
    obtain ⟨c', h1, h2⟩ := h
    rw [← Q.eq_of_valuation_sub_lt_one h2 hc]
    exact h1⟩ rfl rfl

variable {K₁ : Type} [Field K₁] [Algebra F K₁] [Algebra K K₁] [IsScalarTower F K K₁]
  [FiniteDimensional K K₁]

theorem fibre_card (hK₁ : IsFunctionField F K₁) (Q : Place F K) :
    ((ratPlaces hK₁).filter (fun Q' => Q'.restrict F K = Q)).card =
      Nat.card {Q' : Place F K₁ // Q'.degree = 1 ∧ Q'.restrict F K = Q} :=
  (Abs.natCard_subtype _ (fun Q' => by rw [Finset.mem_filter, mem_ratPlaces])).symm

theorem card_rat (hK : IsFunctionField F K) :
    Nat.card {P : Place F K | P.degree = 1} = (ratPlaces hK).card :=
  Abs.natCard_subtype (p := fun P : Place F K => P ∈ {P : Place F K | P.degree = 1}) _
    (fun _ => mem_ratPlaces)

theorem places_one (hK : IsFunctionField F K) {k : ℕ} {u : K} (C : Cover F K K₁ k u)
    (Bad : Finset (Place F K))
    (hBad : ∀ Q : Place F K, Q.degree = 1 → Q ∉ Bad →
      ∃ c : F, c ≠ 0 ∧ Q.valuation (u - algebraMap F K c) < 1) :
    k * Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q} ≤
        Nat.card {P : Place F K₁ | P.degree = 1} ∧
      Nat.card {P : Place F K₁ | P.degree = 1} ≤
        k * Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q} + k * Bad.card := by
  have h := Abs.one_level (ratPlaces hK) (ratPlaces C.ff) (fun Q' : Place F K₁ => Q'.restrict F K)
    k Bad (Res k u)
    (fun Q' hQ' => mem_ratPlaces.mpr (C.rat Q' (mem_ratPlaces.mp hQ')))
    (fun Q => (fibre_card C.ff Q).trans_le (C.le Q))
    (fun Q hQ hb => by
      obtain ⟨c, hc0, hc⟩ := hBad Q (mem_ratPlaces.mp hQ) hb
      exact (fibre_card C.ff Q).trans
        ((C.eq Q c (mem_ratPlaces.mp hQ) hc0 hc).trans (res_if hc)))
  have e2 : Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q} =
      ((ratPlaces hK \ Bad).filter (Res k u)).card :=
    Abs.natCard_subtype _ (fun Q => by
      rw [Finset.mem_filter, Finset.mem_sdiff, mem_ratPlaces, and_assoc])
  rw [card_rat C.ff, e2]
  exact h

/-- One cover: `|k n₁ - (q + 1)| ≤ 2 g₁ √q + k |Bad|`. -/
theorem count_one_core (hK : IsFunctionField F K) {k : ℕ} {u : K} (C : Cover F K K₁ k u)
    (Bad : Finset (Place F K))
    (hBad : ∀ Q : Place F K, Q.degree = 1 → Q ∉ Bad →
      ∃ c : F, c ≠ 0 ∧ Q.valuation (u - algebraMap F K c) < 1) :
    |(k : ℝ) * (Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q} : ℝ) -
        ((Nat.card F : ℝ) + 1)| ≤
      2 * (genus F K₁ : ℝ) * Real.sqrt (Nat.card F : ℝ) + k * Bad.card := by
  obtain ⟨h1, h2⟩ := places_one hK C Bad hBad
  exact count_real h1 h2 (abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt C.ff C.ex)

variable {K₂ : Type} [Field K₂] [Algebra F K₂] [Algebra K₁ K₂] [IsScalarTower F K₁ K₂]
  [FiniteDimensional K₁ K₂]

theorem places_two (hK : IsFunctionField F K) {k : ℕ} {u u' : K} (C₁ : Cover F K K₁ k u)
    (C₂ : Cover F K₁ K₂ k (algebraMap K K₁ u')) (Bad : Finset (Place F K))
    (hBad : ∀ Q : Place F K, Q.degree = 1 → Q ∉ Bad →
      (∃ c : F, c ≠ 0 ∧ Q.valuation (u - algebraMap F K c) < 1) ∧
      (∃ c : F, c ≠ 0 ∧ Q.valuation (u' - algebraMap F K c) < 1)) :
    k ^ 2 * Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q ∧ Res k u' Q} ≤
        Nat.card {P : Place F K₂ | P.degree = 1} ∧
      Nat.card {P : Place F K₂ | P.degree = 1} ≤
        k ^ 2 * Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q ∧ Res k u' Q} +
          k ^ 2 * Bad.card := by
  have h := Abs.two_level (ratPlaces hK) (ratPlaces C₁.ff) (ratPlaces C₂.ff)
    (fun Q' : Place F K₁ => Q'.restrict F K) (fun Q'' : Place F K₂ => Q''.restrict F K₁)
    k Bad (Res k u) (Res k u')
    (fun Q' hQ' => mem_ratPlaces.mpr (C₁.rat Q' (mem_ratPlaces.mp hQ')))
    (fun Q' hQ' => mem_ratPlaces.mpr (C₂.rat Q' (mem_ratPlaces.mp hQ')))
    (fun Q => (fibre_card C₁.ff Q).trans_le (C₁.le Q))
    (fun Q => (fibre_card C₂.ff Q).trans_le (C₂.le Q))
    (fun Q hQ hb => by
      obtain ⟨c, hc0, hc⟩ := (hBad Q (mem_ratPlaces.mp hQ) hb).1
      exact (fibre_card C₁.ff Q).trans
        ((C₁.eq Q c (mem_ratPlaces.mp hQ) hc0 hc).trans (res_if hc)))
    (fun Q₁ hQ₁ hb => by
      obtain ⟨c, hc0, hc⟩ :=
        (hBad (Q₁.restrict F K) (C₁.rat Q₁ (mem_ratPlaces.mp hQ₁)) hb).2
      have hc' : Q₁.valuation (algebraMap K K₁ u' - algebraMap F K₁ c) < 1 := by
        rw [IsScalarTower.algebraMap_apply F K K₁, ← map_sub]
        exact (valuation_algebraMap_lt_one_iff Q₁ _).mpr hc
      exact (fibre_card C₂.ff Q₁).trans
        ((C₂.eq Q₁ c (mem_ratPlaces.mp hQ₁) hc0 hc').trans (res_if hc)))
  have e2 : Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q ∧ Res k u' Q} =
      ((ratPlaces hK \ Bad).filter (fun Q => Res k u Q ∧ Res k u' Q)).card :=
    Abs.natCard_subtype _ (fun Q => by
      rw [Finset.mem_filter, Finset.mem_sdiff, mem_ratPlaces, and_assoc])
  rw [card_rat C₂.ff, e2]
  exact h

/-- A tower of two covers: `|k² n₂ - (q + 1)| ≤ 2 g₂ √q + k² |Bad|`. -/
theorem count_two_core (hK : IsFunctionField F K) {k : ℕ} {u u' : K} (C₁ : Cover F K K₁ k u)
    (C₂ : Cover F K₁ K₂ k (algebraMap K K₁ u')) (Bad : Finset (Place F K))
    (hBad : ∀ Q : Place F K, Q.degree = 1 → Q ∉ Bad →
      (∃ c : F, c ≠ 0 ∧ Q.valuation (u - algebraMap F K c) < 1) ∧
      (∃ c : F, c ≠ 0 ∧ Q.valuation (u' - algebraMap F K c) < 1)) :
    |((k ^ 2 : ℕ) : ℝ) *
        (Nat.card {Q : Place F K // Q.degree = 1 ∧ Q ∉ Bad ∧ Res k u Q ∧ Res k u' Q} : ℝ) -
        ((Nat.card F : ℝ) + 1)| ≤
      2 * (genus F K₂ : ℝ) * Real.sqrt (Nat.card F : ℝ) + ((k ^ 2 : ℕ) : ℝ) * Bad.card := by
  obtain ⟨h1, h2⟩ := places_two hK C₁ C₂ Bad hBad
  exact count_real h1 h2 (abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt C₂.ff C₂.ex)

end

end Curve
end IndexK
