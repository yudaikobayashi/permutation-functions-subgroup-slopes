/-
Irreducibility of `Y^M - g(X)` over an algebraically closed field, and descent of `ℓ`-th roots
of polynomials from an extension of `F_p` to `F_p`.
-/
import IndexK.Weil.Defs

open Polynomial

namespace IndexK
namespace Weil

universe u

/-- A version of Mathlib's `irreducible_X_pow_sub_C_of_odd` for arbitrary `n ≠ 0`, when `-1` is a
`p`-th power for every prime `p ∣ n`. -/
theorem irreducible_X_pow_sub_C_of_neg_one_pow {K : Type u} [Field K] {n : ℕ} (hn : n ≠ 0)
    (hneg : ∀ p : ℕ, p.Prime → p ∣ n → ∃ c : K, c ^ p = -1) {a : K}
    (ha : ∀ p : ℕ, p.Prime → p ∣ n → ∀ b : K, b ^ p ≠ a) : Irreducible (X ^ n - C a) := by
  induction n using induction_on_primes generalizing K a with
  | zero => exact absurd rfl hn
  | one => simpa using irreducible_X_sub_C a
  | prime_mul p n hp IH =>
    have hn' : n ≠ 0 := by rintro rfl; simp at hn
    rw [mul_comm]
    have irred := irreducible_X_pow_sub_C_of_prime hp (ha p hp (dvd_mul_right _ _))
    apply irreducible_X_pow_mul_sub_C irred
    have := Fact.mk irred
    apply IH hn'
    · intro q hq hqn
      obtain ⟨c, hc⟩ := hneg q hq (dvd_mul_of_dvd_right hqn p)
      exact ⟨algebraMap K _ c, by rw [← map_pow, hc, map_neg, map_one]⟩
    · intro q hq hqn b hb
      obtain ⟨c, hc⟩ := hneg q hq (dvd_mul_of_dvd_right hqn p)
      apply ha q hq (dvd_mul_of_dvd_right hqn p) (c ^ (p + 1) * Algebra.norm K b)
      rw [mul_pow, ← map_pow, hb, norm_root_X_pow_sub_C hp.ne_zero, ← pow_mul,
        mul_comm (p + 1) q, pow_mul, hc, ← mul_assoc, ← pow_add]
      have h1 : (-1 : K) ^ (p + 1 + p) = -1 := Odd.neg_one_pow ⟨p, by ring⟩
      rw [h1]; ring

/-- **Irreducibility of `Y^M - g(X)`** over an algebraically closed field `L`: it suffices that
`g` is not an `ℓ`-th power in `L[X]` for any prime `ℓ ∣ M`. -/
theorem kummerPoly_irreducible {L : Type u} [Field L] [IsAlgClosed L] {M : ℕ} (hM : M ≠ 0)
    (g : L[X]) (hg : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ∀ h : L[X], h ^ ℓ ≠ g) :
    Irreducible (kummerPoly M g) := by
  unfold kummerPoly
  have hmonic : (X ^ M - C g : L[X][X]).Monic := monic_X_pow_sub_C g hM
  rw [hmonic.irreducible_iff_irreducible_map_fraction_map (K := FractionRing L[X]),
    Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  apply irreducible_X_pow_sub_C_of_neg_one_pow hM
  · intro p hp _
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) hp.pos
    refine ⟨algebraMap L[X] (FractionRing L[X]) (C c), ?_⟩
    rw [← map_pow, ← C_pow, hc, C_neg, C_1, map_neg, map_one]
  · intro p hp hpM b hb
    obtain ⟨h, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := L[X])
      hp.pos (hb ▸ isIntegral_algebraMap)
    rw [← map_pow] at hb
    exact hg p hp hpM h (IsFractionRing.injective L[X] (FractionRing L[X]) hb)

/-- Base change of `kummerPoly`. -/
theorem kummerPoly_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (m : ℕ) (g : K[X]) :
    (kummerPoly m g).map (mapRingHom f) = kummerPoly m (g.map f) := by
  simp [kummerPoly]

section descent

variable (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra (ZMod p) L]

/-- The fixed points of `x ↦ x^p` in a field extension of `F_p` are the elements of `F_p`. -/
lemma mem_range_of_pow_eq {x : L} (hx : x ^ p = x) :
    x ∈ Set.range (algebraMap (ZMod p) L) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hP : (X ^ p - X : L[X]) ≠ 0 := by
    intro h
    have := natDegree_X_pow_sub_X (R := L) hp1
    rw [h, natDegree_zero] at this
    omega
  let S : Finset L := Finset.univ.image (algebraMap (ZMod p) L)
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) L).injective, Finset.card_univ,
      ZMod.card]
  have hsub : S ⊆ (X ^ p - X : L[X]).roots.toFinset := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hP]
    simp [← map_pow, ZMod.pow_card]
  have hle : (X ^ p - X : L[X]).roots.toFinset.card ≤ S.card := by
    rw [hScard]
    calc _ ≤ Multiset.card (X ^ p - X : L[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ p - X : L[X]).natDegree := card_roots' _
      _ = p := natDegree_X_pow_sub_X hp1
  have hS := Finset.eq_of_subset_of_card_le hsub hle
  have hxmem : x ∈ S := by
    rw [hS, Multiset.mem_toFinset, mem_roots hP]
    simp [hx]
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hxmem
  exact ⟨z, rfl⟩

/-- **Descent of roots.** If a monic `g₀ ∈ F_p[X]` becomes, up to a nonzero constant, an `ℓ`-th
power over an extension field `L`, then it is an `ℓ`-th power over `F_p`. -/
theorem exists_pow_eq_of_map_eq_pow (g₀ : (ZMod p)[X]) (hg₀ : g₀.Monic) {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {c : L} (hc : c ≠ 0) (h : L[X]) (hh : h ^ ℓ = C c * g₀.map (algebraMap (ZMod p) L)) :
    ∃ h₂ : (ZMod p)[X], h₂ ^ ℓ = g₀ := by
  have hG : (g₀.map (algebraMap (ZMod p) L)).Monic := hg₀.map _
  have hlc : h.leadingCoeff ^ ℓ = c := by
    have := congrArg leadingCoeff hh
    rwa [leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C, hG.leadingCoeff, mul_one] at this
  have ha : h.leadingCoeff ≠ 0 := by
    intro h0; rw [h0, zero_pow hℓ] at hlc; exact hc hlc.symm
  -- the monic root
  set h₁ : L[X] := C h.leadingCoeff⁻¹ * h with hh₁
  have hh₁m : h₁.Monic := by
    rw [Monic, hh₁, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ ha]
  have hh₁pow : h₁ ^ ℓ = g₀.map (algebraMap (ZMod p) L) := by
    rw [hh₁, mul_pow, hh, ← C_pow, ← mul_assoc, ← C_mul, inv_pow, hlc, inv_mul_cancel₀ hc, C_1,
      one_mul]
  -- Frobenius
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have : ExpChar L p := ExpChar.prime Fact.out
  have hfix : (g₀.map (algebraMap (ZMod p) L)).map (frobenius L p)
      = g₀.map (algebraMap (ZMod p) L) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [frobenius_def, ← map_pow, ZMod.pow_card]
  have hσpow : (h₁.map (frobenius L p)) ^ ℓ = h₁ ^ ℓ := by
    rw [← Polynomial.map_pow, hh₁pow, hfix]
  have hσ : h₁.map (frobenius L p) = h₁ := by
    apply eq_of_monic_of_associated (hh₁m.map _) hh₁m
    apply associated_of_dvd_dvd
    · exact (IsIntegrallyClosed.pow_dvd_pow_iff hℓ).mp (dvd_of_eq hσpow)
    · exact (IsIntegrallyClosed.pow_dvd_pow_iff hℓ).mp (dvd_of_eq hσpow.symm)
  have hlift : h₁ ∈ lifts (algebraMap (ZMod p) L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    apply mem_range_of_pow_eq p
    have := congrArg (fun q : L[X] => q.coeff n) hσ
    simpa [coeff_map, frobenius_def] using this
  obtain ⟨h₂, hh₂⟩ := (mem_lifts _).mp hlift
  refine ⟨h₂, ?_⟩
  apply Polynomial.map_injective _ (algebraMap (ZMod p) L).injective
  rw [Polynomial.map_pow, hh₂, hh₁pow]

end descent

/-- A monic polynomial which is an `e`-th power is an `e`-th power of a monic polynomial. -/
lemma exists_monic_pow_eq {F : Type*} [Field F] {f g : F[X]} {e : ℕ} (he : e ≠ 0) (hf : f.Monic)
    (hfg : f = g ^ e) : ∃ g₀ : F[X], g₀.Monic ∧ f = g₀ ^ e := by
  have hlc : g.leadingCoeff ^ e = 1 := by
    have := congrArg leadingCoeff hfg
    rw [leadingCoeff_pow, hf.leadingCoeff] at this
    exact this.symm
  have ha : g.leadingCoeff ≠ 0 := by
    intro h0; rw [h0, zero_pow he] at hlc; exact zero_ne_one hlc
  refine ⟨C g.leadingCoeff⁻¹ * g, ?_, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ ha]
  · rw [mul_pow, ← C_pow, inv_pow, hlc, inv_one, C_1, one_mul, hfg]

end Weil
end IndexK
