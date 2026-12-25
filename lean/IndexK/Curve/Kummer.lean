/-
Kummer covers `K' = K(z)`, `z ^ k = u`, of a function field `K` over a finite field `F` with
`k ∣ |F| - 1`: existence, constant field, genus bound, and the rational places above a
rational place (`exists_kummer`).

The genus formula, the exactness of the constant field and the ramification come from TauCeti
(`TauCeti.two_mul_genus_sub_two_eq_of_pow_eq_of_gcd_ord_eq_one` etc.); the count of rational
places is in `IndexK/Curve/Kummer/Split.lean`.
-/
import IndexK.Curve.Kummer.Split
import TauCeti.FieldTheory.FunctionField.Radical.Genus

open TauCeti Polynomial

open scoped IntermediateField

namespace IndexK
namespace Curve

section Props

variable {F K K' : Type*} [Field F] [Fintype F] [Field K] [Field K'] [Algebra F K]
  [Algebra F K'] [Algebra K K'] [IsScalarTower F K K'] [FiniteDimensional K K']

open scoped Classical in
/-- The properties of a Kummer extension `K' = K(z)`, `z ^ k = u`, where `u` has order one at
some place `R`. -/
theorem kummer_props (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K)
    (k : ℕ) (hk : 2 ≤ k) (hkq : k ∣ Fintype.card F - 1) (u : K) (R : Place F K)
    (hR : R.ord u = 1) (S : Finset (Place F K)) (hS : ∀ Q ∉ S, Q.ord u = 0)
    {z : K'} (hz : z ^ k = algebraMap K K' u) (hgen : K⟮z⟯ = ⊤) :
    IsFunctionField F K' ∧ IsIntegrallyClosedIn F K' ∧ Module.finrank K K' = k ∧
    (2 * (genus F K' : ℤ) - 2 ≤
      k * (2 * (genus F K : ℤ) - 2) + (k - 1) * ∑ Q ∈ S, (Q.degree : ℤ)) ∧
    (∀ Q' : Place F K', Q'.degree = 1 → (Q'.restrict F K).degree = 1) ∧
    (∀ Q : Place F K,
      Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} ≤ k) ∧
    (∀ (Q : Place F K) (c : F), Q.degree = 1 → c ≠ 0 →
      Q.valuation (u - algebraMap F K c) < 1 →
      Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} =
        if c ^ ((Fintype.card F - 1) / k) = 1 then k else 0) ∧
    (∀ Q' : Place F K', (Q'.restrict F K).ord u = 0 → ∀ f : K,
      Q'.ord (algebraMap K K' f) = (Q'.restrict F K).ord f) ∧
    (∀ T : Finset (Place F K'), ∑ Q' ∈ T, Q'.degree ≤
      k * ∑ Q ∈ T.image (fun Q' => Q'.restrict F K), Q.degree) := by
  have hk0 : k ≠ 0 := by omega
  have hkpos : 0 < k := by omega
  have hkF : (k : F) ≠ 0 := natCast_ne_zero_of_dvd_card_sub_one hkq
  have hkK : (k : K) ≠ 0 := by
    rwa [← map_natCast (algebraMap F K), ne_eq, map_eq_zero]
  have hgcd : Int.gcd k (R.ord u) = 1 := by
    rw [hR]
    simp
  have hgcd' : Int.gcd k (R.valuation.ord u) = 1 := by
    rw [Place.ord_valuation]
    exact hgcd
  have hirr : Irreducible (X ^ k - C u : K[X]) :=
    R.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one hk0 hgcd'
  have hsep : Algebra.IsSeparable K K' := isSeparable_of_pow_eq_of_adjoin_eq_top hkK hz hgen
  have hfin : Module.finrank K K' = k :=
    R.valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one hgen hz hgcd'
  have hdvd : ∀ Q ∉ S, (k : ℤ) ∣ Q.ord u := fun Q hQ => by
    rw [hS Q hQ]
    exact dvd_zero _
  refine ⟨hK.finite_extension,
    isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one hK hex hgen hz hkF R hgcd, hfin, ?_,
    fun Q' h => (degree_restrict_eq_one h).1, ?_, ?_, ?_, ?_⟩
  · have hg := two_mul_genus_sub_two_eq_of_pow_eq_of_gcd_ord_eq_one hK hex hgen hz hkF S hdvd
      R hgcd
    have hsum : ∑ Q ∈ S, ((k : ℤ) - Int.gcd k (Q.ord u)) * (Q.degree : ℤ) ≤
        ((k : ℤ) - 1) * ∑ Q ∈ S, (Q.degree : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h1 : 0 < Int.gcd (k : ℤ) (Q.ord u) :=
        Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast hk0)
      omega
    linarith
  · intro Q
    have h := card_rational_fibre_le (K' := K') Q
    rwa [hfin] at h
  · intro Q c hQ hc0 hc
    split_ifs with h
    · exact card_rational_fibre_eq hK hkpos hkq hz hirr hfin Q hQ hc0
        ((pow_eq_one_iff_exists_pow_eq hkpos hkq hc0).mp h) hc
    · have : IsEmpty {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} :=
        ⟨fun ⟨Q', h1, h2⟩ => h ((pow_eq_one_iff_exists_pow_eq hkpos hkq hc0).mpr
          (exists_pow_eq_of_rational_above hk0 hz h1 (by rw [h2]; exact hc)))⟩
      exact Nat.card_of_isEmpty
  · intro Q' h0 f
    rw [Place.ord_algebraMap_restrict F K Q' f,
      Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord F K (P' := Q') hgen hz hkF
        (by rw [h0]; exact dvd_zero _)]
    simp
  · intro T
    have h := sum_degree_le (K := K) T
    rwa [hfin] at h

end Props

open scoped Classical in
/-- **Kummer covers.**  Let `K` be a function field over the finite field `F` with exact
constant field, `k ≥ 2` a divisor of `|F| - 1`, and `u ∈ K` a function with a simple zero at
some place `R`, all of whose zeros and poles are in the finite set `S`.  Then there is a
function field `K' ⊇ K` of degree `k` with the same constant field (`K' = K(z)`, `z ^ k = u`)
such that `2g' - 2 ≤ k (2g - 2) + (k - 1) deg S`, and over a rational place `Q` of `K` at which
`u` is a unit with residue `c` there are exactly `k` rational places of `K'` if
`c ^ ((|F| - 1) / k) = 1`, and none otherwise. -/
theorem exists_kummer {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K)
    (k : ℕ) (hk : 2 ≤ k) (hkq : k ∣ Fintype.card F - 1) (u : K) (R : Place F K)
    (hR : R.ord u = 1) (S : Finset (Place F K)) (hS : ∀ Q ∉ S, Q.ord u = 0) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra F K') (_ : Algebra K K')
      (_ : IsScalarTower F K K') (_ : FiniteDimensional K K'),
    IsFunctionField F K' ∧ IsIntegrallyClosedIn F K' ∧ Module.finrank K K' = k ∧
    (2 * (genus F K' : ℤ) - 2 ≤
      k * (2 * (genus F K : ℤ) - 2) + (k - 1) * ∑ Q ∈ S, (Q.degree : ℤ)) ∧
    (∀ Q' : Place F K', Q'.degree = 1 → (Q'.restrict F K).degree = 1) ∧
    (∀ Q : Place F K,
      Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} ≤ k) ∧
    (∀ (Q : Place F K) (c : F), Q.degree = 1 → c ≠ 0 →
      Q.valuation (u - algebraMap F K c) < 1 →
      Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} =
        if c ^ ((Fintype.card F - 1) / k) = 1 then k else 0) ∧
    (∀ Q' : Place F K', (Q'.restrict F K).ord u = 0 → ∀ f : K,
      Q'.ord (algebraMap K K' f) = (Q'.restrict F K).ord f) ∧
    (∀ T : Finset (Place F K'), ∑ Q' ∈ T, Q'.degree ≤
      k * ∑ Q ∈ T.image (fun Q' => Q'.restrict F K), Q.degree) := by
  have hk0 : k ≠ 0 := by omega
  have hgcd' : Int.gcd k (R.valuation.ord u) = 1 := by
    rw [Place.ord_valuation, hR]
    simp
  have hirr : Irreducible (X ^ k - C u : K[X]) :=
    R.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one hk0 hgcd'
  have : Fact (Irreducible (X ^ k - C u : K[X])) := ⟨hirr⟩
  have hz : (AdjoinRoot.root (X ^ k - C u : K[X])) ^ k =
      algebraMap K (AdjoinRoot (X ^ k - C u : K[X])) u := by
    have h := AdjoinRoot.eval₂_root (X ^ k - C u : K[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    exact h
  have hgen : K⟮AdjoinRoot.root (X ^ k - C u : K[X])⟯ = ⊤ :=
    IntermediateField.adjoin_root_eq_top _
  have hfd : FiniteDimensional K (AdjoinRoot (X ^ k - C u : K[X])) :=
    finiteDimensional_of_pow_eq_of_adjoin_eq_top hk0 hz hgen
  exact ⟨AdjoinRoot (X ^ k - C u : K[X]), inferInstance, inferInstance, inferInstance,
    inferInstance, hfd, kummer_props hK hex k hk hkq u R hR S hS hz hgen⟩

end Curve
end IndexK

#print axioms IndexK.Curve.exists_kummer
