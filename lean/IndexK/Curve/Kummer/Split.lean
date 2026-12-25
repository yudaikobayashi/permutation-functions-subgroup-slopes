/-
Rational places of a Kummer extension `K' = K(z)`, `z ^ k = u`, over a rational place `Q` of
`K` at which `u` is a unit with residue `c`: there are `k` of them if `c` is a `k`-th power in
the finite constant field `F` (which contains the `k`-th roots of unity), and none otherwise.
-/
import IndexK.Curve.Kummer.Basic
import IndexK.Curve.Kummer.Roots
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer

open TauCeti Polynomial

open scoped IntermediateField

namespace IndexK
namespace Curve

theorem card_combinatorics {α : Type*} [DecidableEq α] (w : α → ℕ) (hw1 : ∀ P, 1 ≤ w P)
    (T : Finset α) (k : ℕ) (hT : T.card = k) :
    (∀ Q' ∉ T, ¬ (∑ P ∈ insert Q' T, w P ≤ k)) ∧
      (∑ P ∈ T, w P ≤ k → ∀ Q' ∈ T, w Q' = 1) := by
  constructor
  · intro Q' hn hle
    have hge : (insert Q' T).card • 1 ≤ ∑ P ∈ insert Q' T, w P :=
      Finset.card_nsmul_le_sum (insert Q' T) w 1 (fun P _ => hw1 P)
    rw [Finset.card_insert_of_notMem hn, hT, smul_eq_mul, mul_one] at hge
    omega
  · intro hle Q' hQ'
    have h1 := Finset.add_sum_erase T w hQ'
    have hge : (T.erase Q').card • 1 ≤ ∑ x ∈ T.erase Q', w x :=
      Finset.card_nsmul_le_sum (T.erase Q') w 1 (fun P _ => hw1 P)
    rw [Finset.card_erase_of_mem hQ', hT, smul_eq_mul, mul_one] at hge
    have := hw1 Q'
    omega

variable {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
  [Algebra K K'] [IsScalarTower F K K'] [FiniteDimensional K K']

theorem valuation_le_one_of_sub (Q : Place F K) {u : K} {c : F}
    (h : Q.valuation (u - algebraMap F K c) < 1) : Q.valuation u ≤ 1 := by
  have h1 : Q.valuation (algebraMap F K c) ≤ 1 :=
    Q.mem_integers_iff.mp (Q.algebraMap_mem_integers c)
  have h2 : u = (u - algebraMap F K c) + algebraMap F K c := by ring
  rw [h2]
  exact (Q.valuation.map_add _ _).trans (max_le h.le h1)

/-- If a rational place of `K'` lies over a place where `u` has residue `c`, then `c` is a
`k`-th power in `F`. -/
theorem exists_pow_eq_of_rational_above {k : ℕ} (hk : k ≠ 0) {z : K'} {u : K}
    (hz : z ^ k = algebraMap K K' u) {Q' : Place F K'} (hQ' : Q'.degree = 1) {c : F}
    (hc : (Q'.restrict F K).valuation (u - algebraMap F K c) < 1) :
    ∃ b : F, b ^ k = c := by
  have hu1 : Q'.valuation (algebraMap K K' u) ≤ 1 :=
    (valuation_algebraMap_le_one_iff Q' u).mpr (valuation_le_one_of_sub _ hc)
  have hz1 : Q'.valuation z ≤ 1 := by
    by_contra h
    have h2 := one_lt_pow (not_le.mp h) hk
    rw [← map_pow, hz] at h2
    exact absurd hu1 (not_le.mpr h2)
  obtain ⟨a, ha⟩ := (Q'.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp hQ' z
    (Q'.mem_integers_iff.mpr hz1)
  refine ⟨a, ?_⟩
  have ha1 : Q'.valuation (algebraMap F K' a) ≤ 1 :=
    Q'.mem_integers_iff.mp (Q'.algebraMap_mem_integers a)
  have hw : Q'.valuation (∑ i ∈ Finset.range k, z ^ i * algebraMap F K' a ^ (k - 1 - i)) ≤ 1 :=
    Q'.valuation.map_sum_le (fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one (pow_le_one hz1 _) (pow_le_one ha1 _))
  have h3 : Q'.valuation (algebraMap K K' u - algebraMap F K' (a ^ k)) < 1 := by
    rw [map_pow, ← hz, ← geom_sum₂_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_mul' hw le_rfl) (by rwa [one_mul])
  have h4 : Q'.valuation (algebraMap K K' u - algebraMap F K' c) < 1 := by
    have := (valuation_algebraMap_lt_one_iff Q' (u - algebraMap F K c)).mpr hc
    rwa [map_sub, ← IsScalarTower.algebraMap_apply] at this
  exact Q'.eq_of_valuation_sub_lt_one h3 h4

/-- Over a rational place where `u` has a nonzero `k`-th power as residue there are exactly
`k = [K' : K]` rational places. -/
theorem card_rational_fibre_eq [Fintype F] (hK : IsFunctionField F K) {k : ℕ} (hk : 0 < k)
    (hkq : k ∣ Fintype.card F - 1) {z : K'} {u : K} (hz : z ^ k = algebraMap K K' u)
    (hirr : Irreducible (X ^ k - C u : K[X])) (hfin : Module.finrank K K' = k)
    (Q : Place F K) (hQ : Q.degree = 1) {c : F} (hc0 : c ≠ 0) (hb : ∃ b : F, b ^ k = c)
    (hc : Q.valuation (u - algebraMap F K c) < 1) :
    Nat.card {Q' : Place F K' // Q'.degree = 1 ∧ Q'.restrict F K = Q} = k := by
  classical
  have hu : u ∈ Q.integers := Q.mem_integers_iff.mpr (valuation_le_one_of_sub Q hc)
  obtain ⟨φ, hφ⟩ : ∃ φ : Q.integers[X], φ = X ^ k - C ⟨u, hu⟩ := ⟨_, rfl⟩
  have hmapK : φ.map (algebraMap Q.integers K) = X ^ k - C u := by
    rw [hφ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hmin : φ.map (algebraMap Q.integers K) = minpoly K z := by
    rw [hmapK]
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C u hk.ne')
    rw [map_sub, map_pow, aeval_X, aeval_C, hz, sub_self]
  have hres : IsLocalRing.residue Q.integers ⟨u, hu⟩ = algebraMap F Q.ResidueField c := by
    have e : (((⟨u, hu⟩ : Q.integers) - algebraMap F Q.integers c : Q.integers) : K) =
        u - algebraMap F K c := by
      rw [← Q.coe_algebraMap_constants c]
      rfl
    have h0 : IsLocalRing.residue Q.integers (⟨u, hu⟩ - algebraMap F Q.integers c) = 0 := by
      rw [Q.residue_eq_zero_iff_valuation_lt_one, e]
      exact hc
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, IsScalarTower.algebraMap_apply F Q.integers Q.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  have hmapres : φ.map (IsLocalRing.residue Q.integers) =
      (X ^ k - C c : F[X]).map (algebraMap F Q.ResidueField) := by
    simp only [hφ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      hres]
  obtain ⟨hsep, hsplit⟩ := X_pow_sub_C_separable_splits hk hkq hc0 hb
  have hsep' : (φ.map (IsLocalRing.residue Q.integers)).Separable := by
    rw [hmapres]
    exact hsep.map
  have hsplit' : (φ.map (IsLocalRing.residue Q.integers)).Splits := by
    rw [hmapres]
    exact hsplit.map _
  obtain ⟨s, hscard, hs⟩ :=
    Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one (k' := F)
      (F' := K') hK Q hQ z hmin hsep' hsplit'
  choose G hGres hGval using fun a : s => hs a.1 a.2
  have hGinj : Function.Injective G := fun a a' h => by
    have h1 := hGval a
    have h2 := hGval a'
    rw [← h] at h2
    exact Subtype.ext ((G a).eq_of_valuation_sub_lt_one h1 h2)
  obtain ⟨T, hT⟩ : ∃ T : Finset (Place F K'), T = Finset.univ.image G := ⟨_, rfl⟩
  have hTcard : T.card = k := by
    rw [hT, Finset.card_image_of_injective _ hGinj, Finset.card_univ, Fintype.card_coe, hscard,
      hφ, natDegree_X_pow_sub_C]
  have hTres : ∀ Q' ∈ T, Q'.restrict F K = Q := fun Q' h => by
    rw [hT] at h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    exact hGres a
  obtain ⟨hc1, hc2⟩ := card_combinatorics
    (fun P : Place F K' => Place.ramificationIdx K P * Place.relativeDegree F K P)
    (fun P => Nat.mul_le_mul (Place.ramificationIdx_pos K P) (Place.one_le_relativeDegree F K P))
    T k hTcard
  have hmem : ∀ Q' : Place F K', Q'.restrict F K = Q → Q' ∈ T := by
    intro Q' hQ'
    by_contra hn
    have hle := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F K Q (insert Q' T)
      (fun P hP => by
        rcases Finset.mem_insert.mp hP with rfl | h
        · exact hQ'
        · exact hTres P h)
    rw [hfin] at hle
    exact hc1 Q' hn hle
  have hdeg : ∀ Q' ∈ T, Q'.degree = 1 := by
    intro Q' hQ'
    have hle := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F K Q T hTres
    rw [hfin] at hle
    have h1 : Place.ramificationIdx K Q' * Place.relativeDegree F K Q' = 1 := hc2 hle Q' hQ'
    have hf : Place.relativeDegree F K Q' = 1 := Nat.dvd_one.mp (Dvd.intro_left _ h1)
    have h2 := Place.degree_eq_degree_restrict_mul_relativeDegree F K Q'
    rw [hTres Q' hQ', hQ, hf] at h2
    simpa using h2
  have hset : {Q' : Place F K' | Q'.degree = 1 ∧ Q'.restrict F K = Q} = ↑T := by
    ext Q'
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun h => hmem Q' h.2, fun h => ⟨hdeg Q' h, hTres Q' h⟩⟩
  change Nat.card ({Q' : Place F K' | Q'.degree = 1 ∧ Q'.restrict F K = Q}) = k
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, hTcard]

end Curve
end IndexK

#print axioms IndexK.Curve.card_rational_fibre_eq
#print axioms IndexK.Curve.exists_pow_eq_of_rational_above
